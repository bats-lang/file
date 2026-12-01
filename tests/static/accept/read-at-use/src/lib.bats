#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* Every outcome of the positional read, each constructor named, at an
   offset of two halves: the control of the reject fixtures of keyword
   read-at. *)
#pub fn read_second_half {l:agz}{n:pos}{o:addr}
  (f: !$F.fd, buf: !$A.arrx(byte, l, n, o), len: int n): int

implement read_second_half (f, buf, len) =
  case+ $F.file_read_at(f, buf, len, 1, 0) of
  | ~$F.ReadAtSome(k) => k
  | ~$F.ReadAtEnd() => 0
  | ~$F.ReadAtFailed(_) => ~1
