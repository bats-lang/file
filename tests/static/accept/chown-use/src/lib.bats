#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* Every outcome of chown and each id change, each constructor named: the
   control of the reject fixtures of keyword chown. *)
#pub fn chown_own {lb:agz}{n:pos | n < 1048576}{u:nat | u <= 2147483647}
  (path: !$A.borrow(byte, lb, n), path_len: int n, uid: int u): int

implement chown_own (path, path_len, uid) =
  case+ $F.file_chown(path, path_len, $F.SetId(uid), $F.KeepId()) of
  | ~$F.Chowned() => 0
  | ~$F.ChownFailed(_) => 1
