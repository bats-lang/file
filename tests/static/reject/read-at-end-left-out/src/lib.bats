#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* The end of the file is an outcome of its own: leaving it out is not
   exhaustive. *)
#pub fn read_no_end {l:agz}{n:pos}{o:addr}
  (f: !$F.fd, buf: !$A.arrx(byte, l, n, o), len: int n): int

implement read_no_end (f, buf, len) =
  case+ $F.file_read_at(f, buf, len, 0, 0) of
  | ~$F.ReadAtSome(k) => k
  | ~$F.ReadAtFailed(_) => ~1
