#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* The count read is at most the buffer's bytes: index n is past it. *)
#pub fn read_index_past_buffer {l:agz}{n:pos}{o:addr}
  (f: !$F.fd, buf: !$A.arrx(byte, l, n, o), len: int n): int

implement read_index_past_buffer (f, buf, len) =
  case+ $F.file_read_at(f, buf, len, 0, 0) of
  | ~$F.ReadAtSome(k) => byte2int0($A.get<byte>(buf, k))
  | ~$F.ReadAtEnd() => 0
  | ~$F.ReadAtFailed(_) => ~1
