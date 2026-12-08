-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
import Mathlib.Order.Interval.Finset.Fin

open Equiv Equiv.Perm
open D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
open D5.S3.Combinatorics.ArrowWilfDefs (IsLtrMax hat)

theorem maoRow12_word_eq_canonical {n : ℕ} (p : Perm (Fin n)) :
    maoRow12FoataWord p = canonicalWord p := by
  have h : ((Finset.univ.filter (maoRow12CycleMax p)).sort (· ≤ ·)) = cycleMaxima p := by
    unfold cycleMaxima
    congr 1
    ext x
    simp [maoRow12CycleMax, IsCycleMax]
  unfold maoRow12FoataWord canonicalWord
  rw [h]
  rfl

private theorem row12_word_eq_forward {n : ℕ} (p : Perm (Fin (n + 1))) :
    maoRow12FoataWord p = List.ofFn (fun i => foataForward p i) := by
  rw [maoRow12_word_eq_canonical]
  apply List.ext_getElem
  · simp [length_canonicalWord]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

def maoRow12_rotation {n : ℕ} (w : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  (Fin.revPerm.trans w).trans Fin.revPerm

private theorem row12_rotation_word {n : ℕ} (w : Perm (Fin (n + 1))) :
    (List.ofFn (fun i => w i)).reverse.map Fin.rev =
      List.ofFn (fun i => maoRow12_rotation w i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    change (w _).rev = (w ((⟨i, by simpa only [List.length_ofFn] using hj⟩ :
      Fin (n + 1)).rev)).rev
    congr 2
    apply Fin.ext
    simp [Fin.val_rev]

theorem maoRow12_rotation_action {n : ℕ} (p u : Perm (Fin (n + 1))) :
    maoRow12FoataWord u = (maoRow12FoataWord p).reverse.map Fin.rev ↔
      foataForward u = maoRow12_rotation (foataForward p) := by
  rw [row12_word_eq_forward, row12_word_eq_forward, row12_rotation_word]
  exact ⟨fun h => Equiv.ext (congrFun (List.ofFn_injective h)),
    fun h => congrArg (fun w : Perm (Fin (n + 1)) => List.ofFn (fun i => w i)) h⟩

/-- The position-to-value map of a permutation exchanges the two record predicates under inversion. -/
theorem maoRow12_inverse_records {n : ℕ} (p : Perm (Fin n)) :
    maoRow12Lmax p.symm = maoRow12Rmin p := by
  unfold maoRow12Lmax maoRow12Rmin
  congr 1
  refine Finset.card_bij' (fun i _ => p.symm i) (fun j _ => p j) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro j hj
    rw [p.apply_symm_apply]
    by_contra! h
    have hlt : p j < i := lt_of_le_of_ne h fun hEq => by
      rw [← hEq, p.symm_apply_apply] at hj
      exact (lt_irrefl _ hj)
    exact (not_lt_of_ge hj.le) (by simpa using hi (p j) hlt)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro i hi
    rw [p.symm_apply_apply]
    by_contra! h
    have hlt : j < p.symm i := lt_of_le_of_ne h fun hEq => by
      rw [hEq, p.apply_symm_apply] at hi
      exact (lt_irrefl _ hi)
    exact (not_lt_of_ge hi.le) (by simpa using hj (p.symm i) hlt)
  · intro i _
    exact p.apply_symm_apply i
  · intro j _
    exact p.symm_apply_apply j

private theorem row12_prefix_max (w : List ℕ) (i j : ℕ) (hj : j ≤ i) :
    w.getD j 0 ≤ w.getD (Nat.findGreatest (IsLtrMax w) i) 0 := by
  induction i generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp
  | succ i ih =>
    rw [Nat.findGreatest_succ]
    by_cases h : IsLtrMax w (i + 1)
    · rw [ite_eq_left h]
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact (h j hlt).le
      · exact le_rfl
    · rw [ite_eq_right h]
      by_cases hj' : j ≤ i
      · exact ih j hj'
      · have hjEq : j = i + 1 := by omega
        subst j
        have hn : ∃ t, t < i + 1 ∧ w.getD (i + 1) 0 ≤ w.getD t 0 := by
          simpa [IsLtrMax, not_forall, not_lt] using h
        obtain ⟨t, ht, hval⟩ := hn
        exact hval.trans (ih t (by omega))

private theorem row12_oneLine_at {n : ℕ} (w : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    (oneLine w).getD i.val 0 = label (w i) := by
  unfold oneLine
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn]

private theorem row12_oneLine_idx {n : ℕ} (w : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    (oneLine w).idxOf (label (w i)) = i.val := by
  have hi : i.val < (oneLine w).length := by simpa [oneLine] using i.isLt
  have h := (oneLine_nodup w).idxOf_getElem i.val hi
  rwa [← List.getD_eq_getElem _ 0 hi, row12_oneLine_at] at h

private def row12_adjacent {n : ℕ} (w : Perm (Fin (n + 1))) (a b : Fin (n + 1)) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < n + 1),
    w ⟨i, by omega⟩ = a ∧ w ⟨i + 1, hi⟩ = b

/-- A downward permutation edge is precisely a descent in the canonical cycle word. -/
private theorem row12_downward_edge {n : ℕ} (p : Perm (Fin (n + 1)))
    (a b : Fin (n + 1)) (hba : b < a) :
    p a = b ↔ row12_adjacent (foataForward p) a b := by
  let w := foataForward p
  let i := w.symm a
  have hwi : w i = a := w.apply_symm_apply a
  have hi : (oneLine w).idxOf (label a) = i.val := by
    simpa only [hwi] using row12_oneLine_idx w i
  have hhat : label (p a) = hat (oneLine w) (label a) := by
    rw [← inverseAt_foataForward p a, label_inverseAt]
  have hlen : (oneLine w).length = n + 1 := by simp [oneLine]
  change p a = b ↔ row12_adjacent w a b
  constructor
  · intro h
    rw [h, hat, hi] at hhat
    split at hhat
    · rename_i ht
      have hj : i.val + 1 < n + 1 := by simpa only [hlen] using ht.1
      refine ⟨i.val, hj, hwi, label_injective ?_⟩
      rw [← row12_oneLine_at w ⟨i.val + 1, hj⟩]
      exact hhat.symm
    · have hle := row12_prefix_max (oneLine w) i.val i.val le_rfl
      rw [row12_oneLine_at w i, hwi, ← hhat] at hle
      exact ((label_strictMono hba).not_ge hle).elim
  · rintro ⟨j, hj, ha, hb⟩
    let k : Fin (n + 1) := ⟨j, by omega⟩
    let l : Fin (n + 1) := ⟨j + 1, hj⟩
    have ha' : w k = a := ha
    have hb' : w l = b := hb
    have hk : (oneLine w).idxOf (label a) = j := by
      simpa only [ha'] using row12_oneLine_idx w k
    have hrec : ¬ IsLtrMax (oneLine w) (j + 1) := by
      intro h
      have hh := h j (by omega)
      change (oneLine w).getD k.val 0 < (oneLine w).getD l.val 0 at hh
      rw [row12_oneLine_at, row12_oneLine_at, ha', hb'] at hh
      exact (label_strictMono hba).not_gt hh
    apply label_injective
    rw [hhat, hat, hk, ite_eq_left ⟨by simpa only [hlen] using hj, hrec⟩]
    change (oneLine w).getD l.val 0 = label b
    rw [row12_oneLine_at, hb']

private theorem row12_adjacent_rotated {n : ℕ} (w : Perm (Fin (n + 1))) (a b : Fin (n + 1)) :
    row12_adjacent (maoRow12_rotation w) b.rev a.rev ↔ row12_adjacent w a b := by
  have transport (v : Perm (Fin (n + 1))) (x y : Fin (n + 1)) :
      row12_adjacent v x y → row12_adjacent (maoRow12_rotation v) y.rev x.rev := by
    rintro ⟨i, hi, hx, hy⟩
    refine ⟨n - (i + 1), by omega, ?_, ?_⟩
    · change (v (⟨n - (i + 1), _⟩ : Fin (n + 1)).rev).rev = y.rev
      rw [show (⟨n - (i + 1), by omega⟩ : Fin (n + 1)).rev =
        ⟨i + 1, hi⟩ from Fin.ext (by simp only [Fin.val_rev]; omega), hy]
    · change (v (⟨n - (i + 1) + 1, _⟩ : Fin (n + 1)).rev).rev = x.rev
      rw [show (⟨n - (i + 1) + 1, by omega⟩ : Fin (n + 1)).rev =
        ⟨i, by omega⟩ from Fin.ext (by simp only [Fin.val_rev]; omega), hx]
  constructor
  · intro h
    have hr : maoRow12_rotation (maoRow12_rotation w) = w := by
      apply Equiv.ext
      intro i
      change ((w i.rev.rev).rev).rev = w i
      simp
    simpa only [hr, Fin.rev_rev] using transport (maoRow12_rotation w) b.rev a.rev h
  · exact transport w a b

private theorem row12_reflect_edge {n : ℕ} {p u : Perm (Fin (n + 1))}
    (hw : foataForward u = maoRow12_rotation (foataForward p))
    {a b : Fin (n + 1)} (hba : b < a) :
    u b.rev = a.rev ↔ p a = b := by
  rw [row12_downward_edge u _ _ (Fin.rev_lt_rev.mpr hba), hw,
    row12_adjacent_rotated, ← row12_downward_edge p _ _ hba]

private def row12_min_at {n : ℕ} (p : Perm (Fin n)) (x : Fin n) : Prop :=
  ∀ j, x < j → p x < p j

private theorem row12_min_below_diagonal {n : ℕ} {p : Perm (Fin n)} {x : Fin n}
    (h : row12_min_at p x) : p x ≤ x := by
  have hm : (Finset.Ioi x).map p.toEmbedding ⊆ Finset.Ioi (p x) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_Ioi.mpr (h y (Finset.mem_Ioi.mp hy))
  by_contra! hlt
  have hsub : Finset.Ioi (p x) ⊂ Finset.Ioi x := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro z hz
      exact Finset.mem_Ioi.mpr (hlt.trans (Finset.mem_Ioi.mp hz))
    · intro he
      have hx : p x ∈ Finset.Ioi x := Finset.mem_Ioi.mpr hlt
      rw [← he] at hx
      exact lt_irrefl _ (Finset.mem_Ioi.mp hx)
  have hc := Finset.card_le_card hm
  rw [Finset.card_map] at hc
  exact (Finset.card_lt_card hsub).not_ge hc

/-- A diagonal minimum is characterized by the absence of any downward edge across its label. -/
private theorem row12_diagonal_min {n : ℕ} (p : Perm (Fin n)) (x : Fin n) :
    p x = x ∧ row12_min_at p x ↔
      ∀ a, ¬ (x ≤ a ∧ p a ≤ x ∧ p a < a) := by
  constructor
  · rintro ⟨hfix, hmin⟩ a ⟨ha, hb, hab⟩
    rcases lt_or_eq_of_le ha with hlt | rfl
    · exact hb.not_gt (hfix ▸ hmin a hlt)
    · exact hab.ne hfix
  · intro h
    have hupper (y : Fin n) (hy : x < y) : x < p y :=
      lt_of_not_ge fun hle => h y ⟨hy.le, hle, hle.trans_lt hy⟩
    have hge : x ≤ p x := le_of_not_gt fun hlt => h x ⟨le_rfl, hlt.le, hlt⟩
    have hm : (Finset.Ioi x).map p.toEmbedding = Finset.Ioi x := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
        exact Finset.mem_Ioi.mpr (hupper y (Finset.mem_Ioi.mp hy))
      · rw [Finset.card_map]
    have hfix : p x = x := by
      rcases lt_or_eq_of_le hge with hlt | he
      · have hx : p x ∈ Finset.Ioi x := Finset.mem_Ioi.mpr hlt
        rw [← hm] at hx
        obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_Ioi.mp hy).ne (p.injective he).symm |>.elim
      · exact he.symm
    exact ⟨hfix, fun y hy => by rw [hfix]; exact hupper y hy⟩

/-- Reflect the graph point across the antidiagonal, as in Mao's Proposition 5.8. -/
private theorem row12_transport_min {n : ℕ} {p u : Perm (Fin (n + 1))}
    (hw : foataForward u = maoRow12_rotation (foataForward p))
    {x : Fin (n + 1)} (hx : row12_min_at p x) :
    u (p x).rev = x.rev ∧ row12_min_at u (p x).rev := by
  have hle := row12_min_below_diagonal hx
  rcases lt_or_eq_of_le hle with hlt | hfix
  · have he := (row12_reflect_edge hw hlt).mpr rfl
    refine ⟨he, ?_⟩
    intro z hz
    rw [he]
    by_contra! h
    have hzlt : u z < x.rev := lt_of_le_of_ne h fun heq =>
      hz.ne (u.injective (he.trans heq.symm))
    have href : z.rev < (u z).rev := Fin.rev_lt_rev.mpr (hzlt.trans ((Fin.rev_lt_rev.mpr hlt).trans hz))
    have hd : p (u z).rev = z.rev := (row12_reflect_edge hw href).mp (by simp)
    have ha : x < (u z).rev := by simpa using Fin.rev_lt_rev.mpr hzlt
    have hb : z.rev < p x := by simpa using Fin.rev_lt_rev.mpr hz
    exact hb.not_gt (hd ▸ hx _ ha)
  · rw [hfix]
    apply (row12_diagonal_min u x.rev).mpr
    have hp := (row12_diagonal_min p x).mp ⟨hfix, hx⟩
    rintro a ⟨ha, hb, hab⟩
    have href : a.rev < (u a).rev := Fin.rev_lt_rev.mpr hab
    have hd : p (u a).rev = a.rev := (row12_reflect_edge hw href).mp (by simp)
    have ha' : a.rev ≤ x := by simpa using Fin.rev_le_rev.mpr ha
    have hb' : x ≤ (u a).rev := by simpa using Fin.rev_le_rev.mpr hb
    exact hp _ ⟨hb', hd ▸ ha', hd ▸ href⟩

private theorem row12_rmin_invariance {n : ℕ} (p u : Perm (Fin (n + 1)))
    (hw : foataForward u = maoRow12_rotation (foataForward p)) :
    maoRow12Rmin p = maoRow12Rmin u := by
  have hback : foataForward p = maoRow12_rotation (foataForward u) := by
    rw [hw]
    apply Equiv.ext
    intro i
    change foataForward p i = ((foataForward p i.rev.rev).rev).rev
    simp
  unfold maoRow12Rmin
  congr 1
  refine Finset.card_bij' (fun x _ => (p x).rev) (fun y _ => (u y).rev) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (row12_transport_min hw hx).2
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (row12_transport_min hback hy).2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [(row12_transport_min hw hx).1, Fin.rev_rev]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [(row12_transport_min hback hy).1, Fin.rev_rev]

/-- The prescribed positive record count gives Mao's pointwise equation at every size. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro n p u hw
  cases n with
  | zero =>
    simp [maoRow12Lmax, maoRow12Rmin]
  | succ n =>
    rw [maoRow12_inverse_records u, row12_rmin_invariance p u ((maoRow12_rotation_action p u).mp hw)]
