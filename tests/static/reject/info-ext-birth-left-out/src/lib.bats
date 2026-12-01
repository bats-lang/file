#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* A match on a birth time that names every constructor but BirthNotOnPlatform:
   a platform with no birth time would go unseen. *)
#pub fn birth_seconds (b: $F.file_birth): int

implement birth_seconds (b) =
  case+ b of
  | ~$F.BirthTime(t, _) => (case+ t of ~$F.FileU64(_, _, _, d) => d)
  | ~$F.BirthNotReported() => ~1
  | ~$F.BirthBeforeEpoch() => ~2
