#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* An id is at most 2147483647, the range file_info's owner is in: 2147483648
   is not one. *)
#pub fn chown_past_int {lb:agz}{n:pos | n < 1048576}
  (path: !$A.borrow(byte, lb, n), path_len: int n): int

implement chown_past_int (path, path_len) =
  case+ $F.file_chown(path, path_len, $F.KeepId(), $F.SetId(2147483648)) of
  | ~$F.Chowned() => 0
  | ~$F.ChownFailed(_) => 1
