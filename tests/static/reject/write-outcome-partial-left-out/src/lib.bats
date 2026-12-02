#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* write-outcome (#60): a match that leaves out PartialWrite, as a count
   did (some bytes taken for all of them): not every case is handled, so
   it is rejected *)
fn missing {n:int} (o: $F.write_outcome(n)): bool =
  case+ o of
  | ~$F.FullWrite(_) => true
  | ~$F.EmptyWrite() => false
  | ~$F.FailedWrite(_) => false
