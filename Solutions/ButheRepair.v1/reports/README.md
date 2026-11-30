# One offline research report

`BUTHE_REPAIR_REPORT.html` is the single reader-facing report. It uses static MathML and an embedded, unmodified STIX Two Math font; it needs no CDN, browser extension or network request. Exact key Lean/C source bytes are embedded as downloadable files, with line numbers and SHA-256. Execution receipts are downloadable inside the report as well. The font and its SIL Open Font License are preserved in `fonts/` and inside the HTML.

Build it using the repository and the corresponding evidence directory from the study bundle:

```sh
/usr/bin/python3 Solutions/ButheRepair.v1/reports/build_report.py \
  --repository "$REPOSITORY" --evidence-root "$EVIDENCE" \
  --refresh "$REPOSITORY/Solutions/ButheRepair.v1/reports/REPORT_REFRESH.json" \
  --output "$REPOSITORY/Solutions/ButheRepair.v1/reports/BUTHE_REPAIR_REPORT.html"
```

This reads actual source files and pinned primary-source/evidence receipts. It verifies source pins and declaration identities before embedding them. It does not compile mathematical proofs or turn an execution receipt into an additional Lean assumption. The `.build.json` sidecar records every embedded source/receipt hash, renderer source hash, font hashes, report timestamp and repository identity.

The focused bundle excludes full paper PDF/TeX files and the outer thesis ZIP. Reading the delivered HTML and compiling the supplied mathematical proofs do not require those paper files. Regenerating this source-audited report does require the exact pinned originals: fetch them using the bundle's source-fetch helper or supply previously downloaded matching bytes. A failed fetch is an external availability limit, not evidence that the source does not exist.

For a relocated bundle, place those pinned primary PDF/TeX files in `EVIDENCE/sources/primary/`, preserving their basenames, or pass `--primary-root DIRECTORY`. Exact expected hashes are mandatory; a historical absolute filename in a receipt is not required to exist on the new machine. Report regeneration also needs the supplemental BKLNW PDF/TeX and the thesis PDF. Their URLs and expected hashes are preserved. The small ancillary numerical-data archive is separate from the full papers.

For exact byte regeneration, retain the same source/evidence/git identities and use `--built-at` with the timestamp in the accepted `.build.json`. The report's visible status remains draft until a reviewed refresh supplies actual completed final receipts. A final refresh JSON has these fields:

```json
{
  "final": true,
  "application_receipt": "finite/clean-all-work-v2/RESULT.json",
  "final_receipts": ["integration/FINAL_ACCEPTED_RUN/RESULT.json"],
  "canonical_status": "Exact completed canonical registration and audit status",
  "local_commit": "Full reviewed local commit",
  "commit_status": "Which proof sources this commit records",
  "bundle_status": "Exact completed bundle identity and cleanup status",
  "status_note": "Precise completed scope and remaining limitations"
}
```

The example final-receipt path is a schema placeholder, not a valid verification command. Substitute actual completed receipt paths supplied by the coordinator. Missing/non-completed final receipts are rejected. Pass the reviewed file with `--refresh FILE`. Mathematical input reductions or additional conclusions require source/evidence inspection and a report-text update; a metadata flag alone does not establish them.

Check the actual offline HTML in Chromium using Python Playwright:

```sh
python3 Solutions/ButheRepair.v1/reports/check_report.py \
  --repository "$REPOSITORY" \
  --evidence-root "$EVIDENCE" \
  --report "$REPOSITORY/Solutions/ButheRepair.v1/reports/BUTHE_REPAIR_REPORT.html" \
  --work "$FRESH_OWNED_QA_DIRECTORY"
```

The QA opens the real file offline at 1280×900 and 375×812, checks rendered MathML and embedded font loading, page width, internal targets, source-link opening and keyboard closing, absence of external requests/JavaScript errors, and five actual source downloads against both the report manifest and source bytes. It also downloads a compressed receipt in the browser and compares its decompressed bytes with the original JSON. Every receipt retains both original and compressed hashes. Screenshots, browser/version/executable hash and exact measurements are retained. Use a new QA directory for each report version. This checks presentation and byte delivery; it does not replace Lean proof verification.

`BUTHE_REPAIR_REPORT.inputs.json` inventories every actual renderer input. With the final manifest supplied in `REPORT_REFRESH.json`, the renderer checks every selected compilation source against both that manifest and the accepted source-cold receipt. It distinguishes the isolated statement-type fixture from ordinary application sources. This is a file/receipt provenance inventory, not a new source-claim census or an independent Lean build.

The final archive is named `IEANTN_BUTHE_REPAIR_EVIDENCE.tar.xz`. Its exact hash belongs in the separately supplied `SHA256SUMS`/bundle receipt: embedding that archive hash in a report contained by the same archive would create a self-reference cycle. The report itself embeds exact code and selected receipts; it remains one readable HTML file.

Check every embedded JSON receipt, including exact lossless decompression and
absence of structured HTTP response headers/cookies, using a fresh output file:

```sh
/usr/bin/python3 Solutions/ButheRepair.v1/reports/check_embedded_receipts.py \
  --report "$REPOSITORY/Solutions/ButheRepair.v1/reports/BUTHE_REPAIR_REPORT.html" \
  --evidence-root "$EVIDENCE" --output "$FRESH_JSON_RECEIPT"
```

This validates artifact bytes and export minimization, not mathematical truth.
The final safe source-version and report QA receipts are also preserved under
`Solutions/ButheRepair.v1/evidence/report-final/`. Lee–Nosal and
Lichtman–Pomerance journal cross-version comparisons remain two explicit
provenance obligations; the recovered primary claims and accepted mathematical
proofs are separate from those unresolved comparisons.
