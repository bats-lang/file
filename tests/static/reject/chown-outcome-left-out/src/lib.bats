#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* A match on chown that names only Chowned: a refused change (a
   PermissionDenied) would go unseen. *)
#pub fn chown_unseen {lb:agz}{n:pos | n < 1048576}
  (path: !$A.borrow(byte, lb, n), path_len: int n): int

implement chown_unseen (path, path_len) =
  case+ $F.file_chown(path, path_len, $F.KeepId(), $F.KeepId()) of
  | ~$F.Chowned() => 0
