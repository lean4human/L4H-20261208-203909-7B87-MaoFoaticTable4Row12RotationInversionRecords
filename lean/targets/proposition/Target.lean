import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev

open Equiv Equiv.Perm

/-- The representative of a cycle is its largest label. -/
def maoRow12CycleMax {n : ℕ} (p : Perm (Fin n)) (x : Fin n) : Prop :=
  ∀ y, p.SameCycle x y → y ≤ x

instance {n : ℕ} (p : Perm (Fin n)) (x : Fin n) : Decidable (maoRow12CycleMax p x) := by
  unfold maoRow12CycleMax
  infer_instance

/-- The cycle starting at the given label, including singleton cycles. -/
def maoRow12CycleWord {n : ℕ} (p : Perm (Fin n)) (x : Fin n) : List (Fin n) :=
  if p x = x then [x] else p.toList x

/-- The Foata word lists cycles with their maxima first, in increasing order of maxima. -/
def maoRow12FoataWord {n : ℕ} (p : Perm (Fin n)) : List (Fin n) :=
  ((Finset.univ.filter (maoRow12CycleMax p)).sort (· ≤ ·)).flatMap (maoRow12CycleWord p)

/-- A left-to-right maximum exceeds every earlier entry. -/
def maoRow12Lmax {n : ℕ} (p : Perm (Fin n)) : ℤ :=
  (Finset.univ.filter (fun i => ∀ j, j < i → p j < p i)).card

/-- A right-to-left minimum is smaller than every later entry. -/
def maoRow12Rmin {n : ℕ} (p : Perm (Fin n)) : ℤ :=
  (Finset.univ.filter (fun i => ∀ j, i < j → p i < p j)).card

/-- The Foata word condition specifies u = F⁻¹(Q²(F(p))). Inversion gives τ(p) = u.symm. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p u : Perm (Fin n)),
    maoRow12FoataWord u = (maoRow12FoataWord p).reverse.map Fin.rev →
      maoRow12Lmax p - maoRow12Rmin p = maoRow12Lmax p - maoRow12Lmax u.symm
