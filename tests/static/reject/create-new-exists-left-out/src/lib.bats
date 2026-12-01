#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* A match on the exclusive create that names every constructor but
   CreateNewExists: a lock another holds would go unseen. *)
#pub fn create_or_fail {lb:agz}{n:pos | n < 1048576}
  (path: !$A.borrow(byte, lb, n), path_len: int n): int

implement create_or_fail (path, path_len) =
  case+ $F.file_create_new(path, path_len, $F.WriteOnly(), 384) of
  | ~$F.CreatedNew(f) => (case+ $F.file_close(f) of ~$R.ok(_) => 0 | ~$R.err(_) => 1)
  | ~$F.CreateNewFailed(_) => 3
