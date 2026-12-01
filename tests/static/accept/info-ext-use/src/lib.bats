#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* Every outcome of file_info_ext, each constructor named: the control of
   the reject fixtures of keyword info-ext. *)
fn birth_code (b: $F.file_birth): int =
  case+ b of
  | ~$F.BirthTime(t, ns) => (case+ t of ~$F.FileU64(_, _, _, d) => d + ns)
  | ~$F.BirthNotReported() => ~1
  | ~$F.BirthNotOnPlatform() => ~2
  | ~$F.BirthBeforeEpoch() => ~3

#pub fn use_info_ext {lb:agz}{n:pos | n < 1048576}
  (path: !$A.borrow(byte, lb, n), path_len: int n): int

fn kind_code (k: $F.file_kind): int =
  case+ k of
  | $F.RegularFile() => 0
  | $F.Directory() => 1
  | $F.Symlink() => 2
  | $F.OtherFile() => 3

fn inode_code (i: $F.file_u64): int =
  case+ i of ~$F.FileU64(a, b, c, d) => a + b + c + d

implement use_info_ext (path, path_len) =
  case+ $F.file_info_ext(path, path_len) of
  | ~$F.FileInfoExt(kind, _, _, _, ino, birth) => let
      val ki = kind_code(kind)
      val ic = inode_code(ino)
      val bc = birth_code(birth)
    in ki + ic + bc end
  | ~$F.FileInfoExtFailed(_) => ~1
