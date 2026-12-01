#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* An id is 0 or more: -1, which chown(2) reads as "keep", is not an id
   (KeepId says it). *)
#pub fn chown_minus_one {lb:agz}{n:pos | n < 1048576}
  (path: !$A.borrow(byte, lb, n), path_len: int n): int

implement chown_minus_one (path, path_len) =
  case+ $F.file_chown(path, path_len, $F.SetId(~1), $F.KeepId()) of
  | ~$F.Chowned() => 0
  | ~$F.ChownFailed(_) => 1
