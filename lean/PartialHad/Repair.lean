import PartialHad.Basic
import PartialHad.Parity
import PartialHad.Paley

namespace PartialHad

open Matrix

/-- `N k = 1 + k + k (k - 1) / 2` (natural-number division): the number of sets `S ⊆ Fin k`
with `|S| ≤ 2`. -/
def pairCount (k : ℕ) : ℕ := 1 + k + k * (k - 1) / 2

/-- The columns lying on no run. -/
def badSet {F ι : Type*} {M : ℕ} (R : Fin M → F ↪ ι) : Set ι := (⋃ m, Set.range (R m))ᶜ

-- Round 1: helper lemmas for the repair argument are added in later rounds.

end PartialHad
