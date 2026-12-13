"""Lossless, lazy XML document views: complete sibling lists for every opened element."""
import json
from xml.parsers import expat
from xml.etree import ElementTree as ET


def encoded(s):
    return json.dumps(s, ensure_ascii=False)


def ranges(data):
    """Expat delivers start/end byte indexes in document order, including empty tags."""
    parser = expat.ParserCreate()
    spans = []
    pending = []
    def start(name, attrs):
        pending.append(len(spans))
        spans.append([parser.CurrentByteIndex, None])
    def end(name):
        i = pending.pop()
        pos = parser.CurrentByteIndex
        if data[pos:pos+2] == b"</":
            # Expat places empty nodes directly after '/>', which can be before
            # a parent's close tag with the same name. The opening tag distinguishes it.
            opening = data.find(b">", spans[i][0])+1
            if data[opening-2:opening] == b"/>":
                pos = opening
            else:
                pos = data.index(b">", pos)+1
        spans[i][1] = pos
    parser.StartElementHandler, parser.EndElementHandler = start, end
    parser.Parse(data, True)
    return spans


def produce(get_file, selected_classes, pages, out, *, shared_names=None):
    lines = ["import ASL.DecodeXML", "", "namespace BinaryLCM.ASL.Documents", "",
             "set_option maxRecDepth 8192", "set_option maxHeartbeats 4000000", ""]
    if shared_names is None:
        files = ["encodingindex.xml"] + sorted(pages)
        namespace, module = "Documents", "DecodeDocuments"
    else:
        files = ["shared_pseudocode.xml"]
        namespace, module = "SharedDocument", "DecodeSharedDocument"
        lines[2] = f"namespace BinaryLCM.ASL.{namespace}"
    expand_tags = {"encodingindex", "hierarchy", "node", "decode", "iclass_sect", "regdiagram",
                   "box", "instructiontable", "thead", "tbody", "tr", "instructionsection",
                   "classes", "iclass", "encoding", "ps_section", "ps", "pstext"}
    for j, file in enumerate(files):
        data = get_file(file)
        tree = ET.fromstring(data)
        spans = dict(zip(tree.iter(), ranges(data), strict=True))
        # XML's infoset preserves decoded text. Complete bytes, including formatting,
        # comments and unopened descendants, are separately embedded by include_str.
        lines.append(f'def raw{j} : String := include_str "../xml/{file}"')
        num = 0
        def node(e, mixed=False):
            nonlocal num
            left, right = spans[e]
            # Verify independent positional tokenization by reparsing exactly the
            # recorded bytes as an isolated XML element, before emitting its view.
            fragment = ET.fromstring(data[left:right])
            signature = lambda x: (x.tag, list(x.attrib.items()), x.text, [(k.tag, k.attrib, k.text, k.tail) for k in x])
            if signature(fragment) != signature(e):
                raise ValueError(f"raw span does not round-trip at {file}:{left}+{right-left}")
            # Scalar ISA bit patterns and bit-field headings must have no embedded markup.
            # Their whole semantic content is the XML element's leading text.
            if (e.tag == "c" or e.get("class") in {"bitfield","bitfields"}) and len(e):
                raise ValueError(f"non-scalar bitfield at {file}:{left}")
            attrs = "[" + ",".join(f"({encoded(k)},{encoded(v)})" for k,v in e.attrib.items()) + "]"
            opened = mixed or (e.tag in expand_tags and (e.tag != "iclass_sect" or e.get("id") in selected_classes))
            if shared_names is not None and e.tag == "ps" and e.get("name") not in shared_names:
                opened = False
            if opened:
                children = [node(k, mixed or e.tag == "pstext") for k in e]  # never filter *any* child
                if len(children) > 64:
                    chunks = []
                    for i in range(0,len(children),32):
                        name = f"xml{j}chunk{num}"
                        num += 1
                        lines.append(f"private def {name} : List XML.Element := [" + ",".join(children[i:i+32]) + "]")
                        chunks.append(name)
                    body = "some ([" + ",".join(chunks) + "] : List (List XML.Element)).flatten"
                else:
                    body = "some [" + ",".join(children) + "]"
            else:
                body = "none"
            # Every node has its full byte span and leading character data. Children
            # whose contents are opaque retain their header and their full source span.
            result = f"(.element {encoded(e.tag)} {attrs} {encoded(e.text or '')} {encoded(e.tail or '')} {left} {right-left} ({body}))"
            if len(result) > 1700:
                name = f"xml{j}part{num}"
                num += 1
                lines.append(f"private def {name} : XML.Element := {result}")
                return name
            return result
        expr = node(tree)
        lines.append(f"def tree{j} : XML.Element := {expr}")
    lines.append("def document : String → Option XML.Element")
    lines += [f"  | {encoded(file)} => some tree{i}" for i,file in enumerate(files)]
    lines.append("  | _ => none")
    lines.append(f"end BinaryLCM.ASL.{namespace}")
    (out / f"{module}.lean").write_text("\n".join(lines)+'\n')


def certificates(rows, out):
    """Emit witnesses; Lean recomputes every whole table against the XML DOM."""
    files = ["encodingindex.xml"] + sorted({r["file"] for r in rows})
    groups = ["root"] + sorted({r["hierarchy"][0] for r in rows})
    classes = sorted({r["hierarchy"][1] for r in rows})
    encodings = sorted({r["encoding"] for r in rows})
    lines = ["import ASL.DecodeRoute", "import ASL.DecodeDocuments",
             "", "namespace BinaryLCM.ASL.XMLChecks", "open Documents", "",
             "set_option maxRecDepth 32000", "set_option maxHeartbeats 8000000", ""]
    for i,g in enumerate(groups):
        lines.append(f"private theorem grp{i} : XML.groupRows tree0 {encoded(g)} = some (Tables.children {encoded(g)}) := by rfl")
    for i,c in enumerate(classes):
        lines.append(f"private theorem cls{i} : XML.classRows tree0 {encoded(c)} = some (Tables.encodings {encoded(c)}) := by rfl")
    for i,e in enumerate(encodings):
        row = next(r for r in rows if r["encoding"] == e)
        c, f = row["hierarchy"][1],row["file"]
        lines.append(f"private theorem file{i} : XML.fileFor tree0 {encoded(c)} {encoded(e)} = some {encoded(f)} := by rfl")
        lines.append(f"private theorem page{i} : XML.page tree{files.index(f)} {encoded(f)} {encoded(e)} = Tables.page {encoded(e)} := by rfl")
    for i,r in enumerate(rows):
        g,c = r["hierarchy"]
        e,f = r["encoding"],r["file"]
        enc = encodings.index(e)
        lines += [f"private theorem site{i} : XML.decode tree0 document (loadedWord {i}).toNat = decode (loadedWord {i}).toNat :=",
                  f"  route_sound _ _ _ {encoded(g)} {encoded(c)} {encoded(e)} {encoded(f)} tree{files.index(f)}",
                  f"    (by decide) grp0 (by rfl) grp{groups.index(g)} (by rfl) cls{classes.index(c)} (by rfl) file{enc} (by rfl) page{enc}"]
    lines += ["", "theorem all_sites (i : Fin 41) :",
              "    XML.decode tree0 document (loadedWord i).toNat = decode (loadedWord i).toNat :=",
              "  match i with"]
    lines += [f"  | ⟨{i}, _⟩ => site{i}" for i in range(len(rows))]
    lines += ["  | ⟨n+41,h⟩ => by omega", "", "end BinaryLCM.ASL.XMLChecks", ""]
    (out / "DecodeXMLChecks.lean").write_text("\n".join(lines))


def source_checks(rows, out):
    files = ["encodingindex.xml"] + sorted({r["file"] for r in rows})
    encodings = sorted({r["encoding"] for r in rows})
    lines = ["import ASL.DecodeXMLBindings", "import ASL.DecodeXMLChecks", "import ASL.DecodeOperationBytes",
             "", "namespace BinaryLCM.ASL.XMLSources", "open Documents", "",
             "set_option maxRecDepth 32000", "set_option maxHeartbeats 10000000", ""]
    for i,e in enumerate(encodings):
        row = next(r for r in rows if r["encoding"] == e)
        f = row["file"]
        doc = f"tree{files.index(f)}"
        lines.extend([f"private theorem page{i} : XML.page {doc} {encoded(f)} {encoded(e)} = Tables.page {encoded(e)} := by rfl",
                     f"private theorem locals{i} : XML.passages {doc} {encoded(e)} [\"Decode\",\"Postdecode\"] = some (LocalSource.passages {encoded(f)}) := by rfl",
                     f"private theorem execute{i} (fields) : DocumentInput.executeBytes ⟨{encoded(e)},{encoded(f)},fields⟩ = OperationSource.raw {encoded(f)} :=",
                     f"  (DocumentInput.executeBytes_of_text _ {doc} _ (by rfl) ChunkChecks.xml{i}).trans ChunkChecks.bytes{i}.symm",
                     f"private theorem state{i} (fields) : DocumentInput.state ⟨{encoded(e)},{encoded(f)},fields⟩ = Local.initial ⟨{encoded(e)},{encoded(f)},fields⟩ := by",
                     f"  exact DocumentInput.state_eq _ {doc} (by rfl) page{i} locals{i}"])
    for i,r in enumerate(rows):
        enc = encodings.index(r["encoding"])
        e,f = encoded(r["encoding"]),encoded(r["file"])
        lines.extend([f"private theorem site{i} : ∃ d, XML.decode tree0 document (loadedWord {i}).toNat = some d ∧",
                     "    DocumentInput.state d = Local.initial d ∧ DocumentInput.executeBytes d = OperationSource.raw d.file := by",
                     f"  have eqv := XMLChecks.all_sites ({i} : Fin 41)",
                     f"  change XML.decode tree0 document (loadedWord {i}).toNat = decode (loadedWord {i}).toNat at eqv",
                     "  rw [eqv]",
                     f"  refine ⟨⟨{e},{f}, _⟩, rfl, state{enc} _, execute{enc} _⟩"])
    lines.extend(["", "theorem all_sites (i : Fin 41) : ∃ d,",
            "    XML.decode tree0 document (loadedWord i).toNat = some d ∧",
            "    DocumentInput.state d = Local.initial d ∧",
            "    DocumentInput.executeBytes d = OperationSource.raw d.file :=",
            "  match i with"])
    lines += [f"  | ⟨{i}, _⟩ => site{i}" for i in range(len(rows))]
    lines += ["  | ⟨n+41,h⟩ => by omega", "", "end BinaryLCM.ASL.XMLSources", ""]
    (out/"DecodeSourceChecks.lean").write_text("\n".join(lines))


def operation_bytes(rows, read, out):
    """Factor large UTF-8 list reductions into checked 24-character ASCII strings."""
    files = ["encodingindex.xml"] + sorted({r["file"] for r in rows})
    encodings = sorted({r["encoding"] for r in rows})
    lines = ["import ASL.DecodeBytes", "import ASL.DecodeTexts", "import ASL.DecodeDocuments", "import ASL.OperationSource",
             "namespace BinaryLCM.ASL.ChunkChecks", "open Documents", "set_option maxRecDepth 32000",
             "set_option maxHeartbeats 8000000", ""]
    for i,e in enumerate(encodings):
        f = next(r["file"] for r in rows if r["encoding"] == e)
        texts = ET.fromstring(read(f)).findall(".//pstext[@section='Execute']")
        if len(texts) != 1:
            raise ValueError(f"expected unique Execute in {f}")
        raw = "".join(texts[0].itertext())
        if not raw.isascii():
            raise ValueError(f"expected ASCII in {f}")
        chunks = [raw[i:i+24] for i in range(0,len(raw),24)]
        chunks_s = "[" + ",".join(encoded(x) for x in chunks) + "]"
        lines += [f"def chunks{i} : List String := {chunks_s}",
                  f'theorem xml{i} : XML.passages tree{files.index(f)} {encoded(e)} ["Execute"] = some [String.join chunks{i}] := by rfl',
                  f"theorem bytes{i} : OperationSource.raw {encoded(f)} = some (CheckedText.bytes (String.join chunks{i})) := by",
                  "  rw [CheckedText.bytes_join]", "  rfl", ""]
    lines += ["end BinaryLCM.ASL.ChunkChecks", ""]
    (out/"DecodeOperationBytes.lean").write_text("\n".join(lines))
