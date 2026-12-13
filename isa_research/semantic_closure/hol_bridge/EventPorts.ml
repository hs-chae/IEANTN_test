(* A total sum-of-products representation of the actual native event type.
   The final four cases admit even arbitrary histories injected by other ISAs
   or the original nondeterministic relation. *)
new_type_abbrev("closure_event_payload",
  `:((int64#num)+(int64#num))+
    ((int64#int64#bool)+((int64#int64)+((int64#int64#num)+((int64#num)+int64))))`);;

let closure_either = new_recursive_definition sum_RECURSION
  `(!a f g. closure_either (f:A->C) (g:B->C) (INL a) = f a) /\
   (!b f g. closure_either (f:A->C) (g:B->C) (INR b) = g b)`;;

let closure_event_encode = new_recursive_definition uarch_event_RECURSION
  `(!p. (closure_event_encode (EventLoad p:uarch_event):closure_event_payload) = INL(INL p)) /\
   (!p. closure_event_encode (EventStore p) = INL(INR p)) /\
   (!p. closure_event_encode (EventJump p) = INR(INL p)) /\
   (!p. closure_event_encode (EventDIV p) = INR(INR(INL p))) /\
   (!p. closure_event_encode (EventX86PEXT p) = INR(INR(INR(INL p)))) /\
   (!p. closure_event_encode (EventX86POPCNT p) = INR(INR(INR(INR(INL p))))) /\
   (!p. closure_event_encode (EventX86Opmask p) = INR(INR(INR(INR(INR p)))))`;;

let closure_event_decode = new_definition
 `closure_event_decode (code:closure_event_payload):uarch_event =
    closure_either (closure_either EventLoad EventStore)
      (closure_either EventJump
        (closure_either EventDIV (closure_either EventX86PEXT
          (closure_either EventX86POPCNT EventX86Opmask)))) code`;;

let CLOSURE_EVENT_DECODE_ENCODE = prove
 (`!e:uarch_event. closure_event_decode(closure_event_encode e)=e`,
  MATCH_MP_TAC uarch_event_INDUCT THEN
  REWRITE_TAC[closure_event_encode;closure_event_decode;closure_either]);;

let CLOSURE_EVENT_ENCODE_DECODE = prove
 (`!p:closure_event_payload. closure_event_encode(closure_event_decode p)=p`,
  REPEAT(MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC) THEN
  REWRITE_TAC[closure_event_encode;closure_event_decode;closure_either]);;

let CLOSURE_EVENT_LIST_ISO = prove
 (`(!h:uarch_event list. MAP closure_event_decode (MAP closure_event_encode h)=h) /\
   (!l:closure_event_payload list. MAP closure_event_encode (MAP closure_event_decode l)=l)`,
  CONJ_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP;CLOSURE_EVENT_DECODE_ENCODE;CLOSURE_EVENT_ENCODE_DECODE]);;

let CLOSURE_EVENT_LIST_PORTS = prove
 (`(!h a n. MAP closure_event_encode (CONS (EventLoad(a,n)) h) =
              CONS (INL(INL(a,n))) (MAP closure_event_encode h)) /\
   (!h a n. MAP closure_event_encode (CONS (EventStore(a,n)) h) =
              CONS (INL(INR(a,n))) (MAP closure_event_encode h)) /\
   (!h a b k. MAP closure_event_encode (CONS (EventJump(a,b,k)) h) =
              CONS (INR(INL(a,b,k))) (MAP closure_event_encode h))`,
  REWRITE_TAC[MAP;closure_event_encode]);;
