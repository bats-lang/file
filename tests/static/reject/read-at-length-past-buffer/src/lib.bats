#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* The length asked is the buffer's: a length of more bytes than the
   buffer holds is refused. *)
#pub fn read_more_than_buffer {l:agz}{n:pos}{o:addr}
  (f: !$F.fd, buf: !$A.arrx(byte, l, n, o), len: int (n + 1)): int

implement read_more_than_buffer (f, buf, len) =
  case+ $F.file_read_at(f, buf, len, 0, 0) of
  | ~$F.ReadAtSome(k) => k
  | ~$F.ReadAtEnd() => 0
  | ~$F.ReadAtFailed(_) => ~1
