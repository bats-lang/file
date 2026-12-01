#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* A half is under 2^31: 2147483648 is not one (the offset would not be
   under 2^62, and the int that holds it would be negative). *)
#pub fn read_high_past_bits {l:agz}{n:pos}{o:addr}
  (f: !$F.fd, buf: !$A.arrx(byte, l, n, o), len: int n): int

implement read_high_past_bits (f, buf, len) =
  case+ $F.file_read_at(f, buf, len, 2147483648, 0) of
  | ~$F.ReadAtSome(k) => k
  | ~$F.ReadAtEnd() => 0
  | ~$F.ReadAtFailed(_) => ~1
