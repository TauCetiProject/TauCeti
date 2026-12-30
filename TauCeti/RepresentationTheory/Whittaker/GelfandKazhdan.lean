/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.RegularCharacter
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Antitranspose
import TauCeti.Algebra.Order.BigOperators.Group.LocallyFinite
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DoubleCoset
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.Involution
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Topology.Algebra.Matrix.Rank
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Instances.Matrix

/-!
# The Gelfand–Kazhdan theorem on bi-equivariant distributions on `GLₙ`

Let `F` be a nonarchimedean local field, `N` the group of upper unitriangular matrices in
`GLₙ₊₁(F)`, and `ψ` a nontrivial additive character of `F`. It defines the generic
character `ψ_N(u) = ψ(u₀₁ + u₁₂ + ⋯)` of `N`. The theorem of Gelfand and Kazhdan says that a
distribution on `GLₙ₊₁(F)` which transforms by `ψ_N` under left translation by `N`, and by the
inverse of `ψ_N` under right translation, is invariant under the reflection of matrices in the
antidiagonal, an anti-automorphism of `GLₙ₊₁(F)` which preserves `N`. It is the analytic input for
the uniqueness of Whittaker models of irreducible admissible representations of `GLₙ₊₁(F)`, which
is not proved here.

The characters and the distributions may take values in any field of characteristic zero, and in any
vector space over it. No continuity of `ψ` is needed: if the kernel of `ψ` is not
open and `n ≥ 1`, then zero is the only such distribution.

The proof applies the criterion `TauCeti.sub_congrLeftₗ_mem_eigendistributionKer` to the action
`(u, u') • g = u g u'⁻¹` of `N × N`.

* The orbits are separated by the ranks of the lower left corners, which are lower semicontinuous,
  and by certain minors, which are continuous where these ranks are constant.
* Each orbit contains a monomial matrix `g = P_w D`. If `ψ_N(u) = ψ_N(u')` whenever `u g = g u'`,
  then tests with elementary matrices show that at each step `w⁻¹` either descends or ascends by
  one, with equal diagonal entries in the second case. This forces `g` to be symmetric about the
  antidiagonal.
* Each element of `N` lies in a compact open subgroup.

## Main results

* `TauCeti.apply_congrLeftₗ_antitransposeHomeomorph_eq`: the theorem of Gelfand and Kazhdan.

## References

* I. M. Gelfand and D. A. Kazhdan, *Representations of the group `GL(n,K)` where `K` is a local
  field*, in: Lie groups and their representations (Budapest, 1971), Halsted, 1975, 95–118.
* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §§5–7.
* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GL_n`*, in:
  Lectures on automorphic L-functions, Fields Inst. Monogr. 20, Amer. Math. Soc., 2004, Lecture 4.
-/

public section

open Finset Matrix MulAction Representation ValuativeRel

namespace TauCeti

open UpperUnitriangularGroup

/-! ### Permutations -/

section Perm

variable {m : ℕ} {M : Type*} {p : Equiv.Perm (Fin m)} {c : Fin m → M}

/-- If `p` ascends from `k` to `k + 1`, then `p i < p (k + 1)` for all `i ≤ k`. -/
private theorem lt_of_ascent
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i ∧ c j = c i)
    {k l : Fin m} (hkl : (k : ℕ) + 1 = l) (hp : p k < p l) (i : Fin m) (hi : i ≤ k) :
    p i < p l := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hi)
  induction t generalizing i with
  | zero => rwa [show i = k from Fin.ext ht.symm]
  | succ t ih =>
    let j : Fin m := ⟨i + 1, by omega⟩
    have hj := ih j (Fin.le_def.2 (by simp only [j]; omega)) (by simp only [j]; omega)
    rcases h i j rfl with h' | ⟨h', -⟩
    · exact h'.trans hj
    · have hne : (p i : ℕ) ≠ p l := fun h ↦ by
        have := congrArg Fin.val (p.injective (Fin.ext h))
        omega
      rw [Fin.lt_def] at hj ⊢
      omega

/-- At an inversion of `p`, every step between the two indices is a descent by one. -/
private theorem add_eq_add_of_inversion
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i ∧ c j = c i)
    {i j : Fin m} (hij : i < j) (hp : p j < p i) : (p i + i : ℕ) = p j + j ∧ c j = c i := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.1 hij)
  induction t generalizing j with
  | zero =>
    obtain h' | ⟨h', hc⟩ := h i j (by omega)
    · exact absurd h' hp.not_gt
    · exact ⟨by omega, hc⟩
  | succ t ih =>
    let k : Fin m := ⟨i + t + 1, by omega⟩
    have hik : i < k := Fin.lt_def.2 (by simp only [k]; omega)
    have hkj : (k : ℕ) + 1 = j := by simp only [k]; omega
    obtain h' | ⟨h', hc⟩ := h k j hkj
    · exact absurd (lt_of_ascent h hkj h' i hik.le) hp.not_gt
    · have hne : (p i : ℕ) ≠ p k := fun h ↦ hik.ne (p.injective (Fin.ext h))
      have := ih hik (Fin.lt_def.2 (by rw [Fin.lt_def] at hp; omega)) rfl
      exact ⟨by omega, hc.trans this.2⟩

/-- A permutation of `Fin m` each of whose steps is an ascent or a descent by one is an
involution. If a tuple `c` is constant along the descents by one, then it is invariant. -/
private theorem apply_apply_eq_of_forall_step
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i ∧ c j = c i)
    (i : Fin m) : p (p i) = i ∧ c (p i) = c i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (p i) i with hi | hi | hi
    · have := ih _ hi
      have hpi := p.injective this.1
      exact ⟨hpi, by rw [← this.2, hpi]⟩
    · exact ⟨by rw [hi, hi], by rw [hi]⟩
    · obtain ⟨k, rfl⟩ := p.surjective i
      rcases lt_trichotomy k (p k) with hk | hk | hk
      · exact absurd hi (by rw [(ih k hk).1]; exact hk.not_gt)
      · exact absurd hi (by rw [← hk, ← hk]; exact lt_irrefl _)
      · have := add_eq_add_of_inversion h hk hi
        have hk' : k = p (p k) := Fin.ext (by omega)
        exact ⟨congrArg p hk'.symm, hk' ▸ this.2⟩

end Perm

/-! ### The orbits of `N × N` on `GLₙ₊₁` -/

section Orbit

variable {F : Type*} [Field F] {n : ℕ} {A : Type*} [CommGroup A] {ψ : AddChar F A}

local notation "N" => (upperUnitriangularGroup (Fin (n + 1)) F)

/-- The entries of a monomial matrix. -/
private theorem coe_monomial_apply (w : Equiv.Perm (Fin (n + 1))) (d : Fin (n + 1) → Fˣ)
    (a b : Fin (n + 1)) :
    ((permutationGL w * GeneralLinearGroup.diagonal d : GL (Fin (n + 1)) F) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F) a b = if w.symm a = b then (d b : F) else 0 := by
  simp [mul_diagonal, PEquiv.toMatrix_apply]

/-- Test the hypothesis of `antitranspose_monomial_eq` on the matrices `1 + y E_{i,i+1}`. -/
private theorem adjacentChar_step {w : Equiv.Perm (Fin (n + 1))} {d : Fin (n + 1) → Fˣ}
    (h : ∀ u u' : N, (u : GL (Fin (n + 1)) F) * (permutationGL w * GeneralLinearGroup.diagonal d) =
      (permutationGL w * GeneralLinearGroup.diagonal d) * (u' : GL (Fin (n + 1)) F) →
        adjacentChar ψ 1 u = adjacentChar ψ 1 u')
    (i : Fin n) (hlt : w.symm i.castSucc < w.symm i.succ) (y : F) :
    ψ y = ψ (∑ t : Fin n, if t.castSucc = w.symm i.castSucc ∧ t.succ = w.symm i.succ then
      ((d (w.symm i.castSucc))⁻¹ : Fˣ) * y * d (w.symm i.succ) else 0) := by
  set g : GL (Fin (n + 1)) F := permutationGL w * GeneralLinearGroup.diagonal d with hg
  let u : N := transvection i.castSucc_lt_succ y
  -- the entries of `g⁻¹ u g`
  have hu (a b : Fin (n + 1)) : ((g⁻¹ * u * g : GL (Fin (n + 1)) F) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F) a b = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) a b +
        if a = w.symm i.castSucc ∧ b = w.symm i.succ then
          ((d (w.symm i.castSucc))⁻¹ : Fˣ) * y * d (w.symm i.succ) else 0 := by
    have hval : ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
        1 + single i.castSucc i.succ y := by
      rw [coe_transvection, coe_transvectionUnit_eq_one_add_single]
    rw [hg, coe_permutationGL_mul_diagGL_inv_mul_mul_apply, hval, Matrix.add_apply, mul_add,
      add_mul]
    congr 1
    · obtain rfl | hab := eq_or_ne a b
      · simp
      · simp [hab]
    · rw [single_apply]
      by_cases h' : a = w.symm i.castSucc ∧ b = w.symm i.succ
      · obtain ⟨rfl, rfl⟩ := h'
        simp
      · rw [ite_eq_right h', ite_eq_right, mul_zero, zero_mul]
        exact fun h'' ↦ h' ⟨by rw [h''.1, w.symm_apply_apply], by rw [h''.2, w.symm_apply_apply]⟩
  have hmem : g⁻¹ * u * g ∈ N := by
    rw [mem_iff, isUpperUnitriangular_def]
    refine ⟨fun a b (hab : b < a) ↦ ?_, fun a ↦ ?_⟩
    · rw [hu, one_apply_ne hab.ne', zero_add, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hab.not_gt hlt
    · rw [hu, one_apply_eq, ite_eq_right, add_zero]
      rintro ⟨rfl, h'⟩
      exact hlt.ne h'
  have := h u ⟨_, hmem⟩ (by simp [mul_assoc])
  rw [adjacentChar_transvection, adjacentChar_apply] at this
  simpa [hu, one_apply_ne, Fin.castSucc_lt_succ.ne] using this

/-- Under the hypothesis of `antitranspose_monomial_eq`, every ascent of `w⁻¹` is an ascent by one,
and the diagonal entries at its two ends agree. -/
private theorem symm_add_one_eq_of_lt (hψ : ψ ≠ 1) {w : Equiv.Perm (Fin (n + 1))}
    {d : Fin (n + 1) → Fˣ}
    (h : ∀ u u' : N, (u : GL (Fin (n + 1)) F) * (permutationGL w * GeneralLinearGroup.diagonal d) =
      (permutationGL w * GeneralLinearGroup.diagonal d) * (u' : GL (Fin (n + 1)) F) →
        adjacentChar ψ 1 u = adjacentChar ψ 1 u')
    (i j : Fin (n + 1)) (hij : (i : ℕ) + 1 = j) (hlt : w.symm i < w.symm j) :
    (w.symm i : ℕ) + 1 = w.symm j ∧ d (w.symm j) = d (w.symm i) := by
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 hψ
  obtain ⟨l, rfl⟩ : ∃ l : Fin n, l.castSucc = i := ⟨⟨i, by omega⟩, rfl⟩
  obtain rfl : l.succ = j := Fin.ext hij
  have key := adjacentChar_step h l hlt
  by_cases hadj : (w.symm l.castSucc : ℕ) + 1 = w.symm l.succ
  · refine ⟨hadj, ?_⟩
    let t : Fin n := ⟨w.symm l.castSucc, by omega⟩
    have hsum (y : F) : (∑ s : Fin n,
        if s.castSucc = w.symm l.castSucc ∧ s.succ = w.symm l.succ then
          ((d (w.symm l.castSucc))⁻¹ : Fˣ) * y * d (w.symm l.succ) else 0) =
        ((d (w.symm l.castSucc))⁻¹ : Fˣ) * y * d (w.symm l.succ) := by
      rw [Finset.sum_eq_single t, ite_eq_left ⟨rfl, Fin.ext hadj⟩]
      · exact fun s _ hs ↦ ite_eq_right fun h' ↦ hs (Fin.castSucc_injective _ h'.1)
      · exact fun ht ↦ absurd (Finset.mem_univ _) ht
    by_contra hne
    -- otherwise `ψ` is trivial on the multiples of `1 - d'/d`, which is nonzero
    set e : F := 1 - ((d (w.symm l.castSucc))⁻¹ : Fˣ) * d (w.symm l.succ) with he
    have he0 : e ≠ 0 := fun h' ↦ hne <| Units.ext <| by
      rw [he, sub_eq_zero, eq_comm, Units.inv_mul_eq_iff_eq_mul, mul_one] at h'
      exact h'
    have := key (e⁻¹ * x)
    rw [hsum, ← mul_inv_eq_one, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul] at this
    refine hx (Eq.trans (congrArg ψ ?_) this)
    calc x = e * (e⁻¹ * x) := (mul_inv_cancel_left₀ he0 x).symm
      _ = _ := by rw [he]; ring
  · refine absurd ((key x).trans ?_) hx
    rw [Finset.sum_eq_zero, AddChar.map_zero_eq_one]
    refine fun s _ ↦ ite_eq_right fun h' ↦ hadj ?_
    rw [← h'.1, ← h'.2, Fin.val_castSucc, Fin.val_succ]

/-- Let `n = P_w diag(d)`, and suppose that `ψ_N(u) = ψ_N(u')` whenever `u n = n u'` with
`u, u' ∈ N`. Then `n` is equal to its antitranspose. -/
private theorem antitranspose_monomial_eq (hψ : ψ ≠ 1) {w : Equiv.Perm (Fin (n + 1))}
    {d : Fin (n + 1) → Fˣ}
    (h : ∀ u u' : N, (u : GL (Fin (n + 1)) F) * (permutationGL w * GeneralLinearGroup.diagonal d) =
      (permutationGL w * GeneralLinearGroup.diagonal d) * (u' : GL (Fin (n + 1)) F) →
        adjacentChar ψ 1 u = adjacentChar ψ 1 u') :
    ((permutationGL w * GeneralLinearGroup.diagonal d : GL (Fin (n + 1)) F) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F).antitranspose =
        (permutationGL w * GeneralLinearGroup.diagonal d : GL (Fin (n + 1)) F) := by
  let p : Equiv.Perm (Fin (n + 1)) := w.symm.trans Fin.revPerm
  have hp := apply_apply_eq_of_forall_step (p := p) (c := fun i ↦ d (w.symm i)) fun i j hij ↦ by
    rcases (w.symm.injective.ne (show i ≠ j by rintro rfl; omega)).lt_or_gt with h' | h'
    · obtain ⟨h₁, h₂⟩ := symm_add_one_eq_of_lt hψ h i j hij h'
      refine .inr ⟨?_, h₂⟩
      simp only [p, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
      omega
    · exact .inl (Fin.rev_lt_rev.2 h')
  ext a b
  rw [antitranspose_apply, coe_monomial_apply, coe_monomial_apply]
  have h₁ := (hp a).1
  have h₂ := (hp a).2
  simp only [p, Equiv.trans_apply, Fin.revPerm_apply] at h₁ h₂
  by_cases hab : w.symm a = b
  · subst hab
    have h₃ : w.symm (w.symm a).rev = a.rev :=
      (Fin.rev_rev _).symm.trans (congrArg Fin.rev h₁)
    rw [ite_eq_left h₃, ite_eq_left rfl, ← h₂, h₃]
  · rw [ite_eq_right hab, ite_eq_right]
    intro h'
    have := (hp b.rev).1
    simp only [p, Equiv.trans_apply, Fin.revPerm_apply, h', Fin.rev_rev] at this
    exact hab (Fin.rev_injective this ▸ rfl)

/-- The action `(u, u') • g = u g u'⁻¹` of `N × N` on `GLₙ₊₁(F)`. -/
@[instance_reducible]
private def unitriangularProdAction : MulAction (N × N) (GL (Fin (n + 1)) F) where
  smul p g := p.1 * g * (p.2 : GL (Fin (n + 1)) F)⁻¹
  -- in both proofs `change` unfolds the scalar multiplication just defined
  one_smul g := by
    change ((1 : N) : GL (Fin (n + 1)) F) * g * ((1 : N) : GL (Fin (n + 1)) F)⁻¹ = g
    simp
  mul_smul p q g := by
    change ((p.1 * q.1 : N) : GL (Fin (n + 1)) F) * g * ((p.2 * q.2 : N) : GL (Fin (n + 1)) F)⁻¹ =
      p.1 * (q.1 * g * (q.2 : GL (Fin (n + 1)) F)⁻¹) * (p.2 : GL (Fin (n + 1)) F)⁻¹
    simp [mul_assoc]

attribute [local instance] unitriangularProdAction

private theorem prod_smul_def (p : N × N) (g : GL (Fin (n + 1)) F) :
    p • g = p.1 * g * (p.2 : GL (Fin (n + 1)) F)⁻¹ := rfl

/-- The character `(u, u') ↦ ψ_N(u) ψ_N(u')⁻¹` of `N × N`. -/
private def prodChar (ψ : AddChar F A) : N × N →* A :=
  (adjacentChar ψ 1).comp (MonoidHom.fst N N) / (adjacentChar ψ 1).comp (MonoidHom.snd N N)

private theorem prodChar_apply (ψ : AddChar F A) (p : N × N) :
    prodChar ψ p = adjacentChar ψ 1 p.1 / adjacentChar ψ 1 p.2 := rfl

/-- The generic character changes to its inverse under the reversal automorphism of `N`. -/
private theorem adjacentChar_reversal (ψ : AddChar F A) (u : N) :
    adjacentChar ψ 1 (reversal F (n + 1) u) = (adjacentChar ψ 1 u)⁻¹ := by
  rw [← map_inv, adjacentChar_apply, adjacentChar_apply]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp [Fin.rev_succ, Fin.rev_castSucc]

/-- The involution `(u, u') ↦ (rev u', rev u)` of `N × N`. The antitranspose intertwines the action
of `N × N` with its twist by this involution. -/
private def prodReversal (p : N × N) : N × N :=
  (reversal F (n + 1) p.2, reversal F (n + 1) p.1)

/-- The involution of `N × N` preserves the character. -/
private theorem prodChar_prodReversal (ψ : AddChar F A) (p : N × N) :
    prodChar ψ (prodReversal p) = prodChar ψ p := by
  rw [prodChar_apply, prodChar_apply, prodReversal, adjacentChar_reversal,
    adjacentChar_reversal, inv_div_inv]

/-- A permutation `w` with `g ∈ N P_w D N`, for `D` the diagonal matrices. -/
private noncomputable def bruhatPerm (g : GL (Fin (n + 1)) F) : Equiv.Perm (Fin (n + 1)) :=
  (exists_eq_mul_permutationGL_mul_diagonal_mul g).choose

/-- The ranks of the lower left corners of `g`, and the leading principal minors of `P_w⁻¹ g` for
`g ∈ N P_w D N`. These determine the double coset of `g` modulo `N`. -/
private noncomputable def orbitInvariant (g : GL (Fin (n + 1)) F) :
    (Fin (n + 1 + 1) × Fin (n + 1 + 1) → ℕ) × (Fin (n + 1) → F) :=
  (fun i ↦ (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).cornerRank i.1 i.2,
    fun j ↦ (((permutationGL (bruhatPerm g))⁻¹ * g : GL (Fin (n + 1)) F) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F).principalMinor (Iic j))

/-- The permutation in the Bruhat normal form depends only on the corner ranks. -/
private theorem bruhatPerm_eq_of_cornerRank_eq {g h : GL (Fin (n + 1)) F}
    (hgh : ∀ i j, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).cornerRank i j =
      (h : Matrix (Fin (n + 1)) (Fin (n + 1)) F).cornerRank i j) :
    bruhatPerm g = bruhatPerm h := by
  obtain ⟨d, u, hu, u', hu', hg⟩ := (exists_eq_mul_permutationGL_mul_diagonal_mul g).choose_spec
  obtain ⟨e, v, hv, v', hv', hh⟩ := (exists_eq_mul_permutationGL_mul_diagonal_mul h).choose_spec
  have hNB : N ≤ upperTriangularGroup (Fin (n + 1)) F :=
    UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
  refine perm_eq_of_cornerRank_eq (hNB hu) (mul_mem (diagGL_mem_upperTriangularGroup d) (hNB hu'))
    (hNB hv) (mul_mem (diagGL_mem_upperTriangularGroup e) (hNB hv')) fun i j ↦ ?_
  have h₁ : u * permutationGL (bruhatPerm g) * (GeneralLinearGroup.diagonal d * u') = g := by
    conv_rhs => rw [hg]
    simp only [bruhatPerm, mul_assoc]
  have h₂ : v * permutationGL (bruhatPerm h) * (GeneralLinearGroup.diagonal e * v') = h := by
    conv_rhs => rw [hh]
    simp only [bruhatPerm, mul_assoc]
  rw [h₁, h₂, hgh]

/-- The invariants are constant on double cosets of `N`. -/
private theorem orbitInvariant_mul_mul {u u' : GL (Fin (n + 1)) F} (hu : u ∈ N) (hu' : u' ∈ N)
    (g : GL (Fin (n + 1)) F) : orbitInvariant (u * g * u') = orbitInvariant g := by
  have hNB : N ≤ upperTriangularGroup (Fin (n + 1)) F :=
    UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
  have hr (i j) := cornerRank_mul_mul (hNB hu) (hNB hu') g i j
  have hw := bruhatPerm_eq_of_cornerRank_eq hr
  refine Prod.ext (funext fun i ↦ hr i.1 i.2) (funext fun j ↦ ?_)
  simp only [orbitInvariant]
  rw [hw]
  obtain ⟨d, v, hv, v', hv', hg⟩ := (exists_eq_mul_permutationGL_mul_diagonal_mul g).choose_spec
  have hg' : g = v * (permutationGL (bruhatPerm g) * GeneralLinearGroup.diagonal d) * v' := hg
  generalize bruhatPerm g = w at hg'
  have h' : u * g * u' =
      u * v * (permutationGL w * GeneralLinearGroup.diagonal d) * (v' * u') := by
    simp only [hg', mul_assoc]
  rw [h', principalMinor_permutationGL_inv_mul w d (mul_mem hu hv) (mul_mem hv' hu'), hg',
    principalMinor_permutationGL_inv_mul w d hv hv']

/-- The invariants separate the double cosets of `N`. -/
private theorem exists_eq_mul_mul_of_orbitInvariant_eq {g h : GL (Fin (n + 1)) F}
    (hgh : orbitInvariant g = orbitInvariant h) : ∃ u ∈ N, ∃ u' ∈ N, h = u * g * u' := by
  have hw : bruhatPerm g = bruhatPerm h :=
    bruhatPerm_eq_of_cornerRank_eq fun i j ↦ congrFun (congrArg Prod.fst hgh) (i, j)
  have hm (j) := congrFun (congrArg Prod.snd hgh) j
  simp only [orbitInvariant] at hm
  obtain ⟨d, u, hu, u', hu', hg⟩ := (exists_eq_mul_permutationGL_mul_diagonal_mul g).choose_spec
  obtain ⟨e, v, hv, v', hv', hh⟩ := (exists_eq_mul_permutationGL_mul_diagonal_mul h).choose_spec
  have hg' : g = u * (permutationGL (bruhatPerm g) * GeneralLinearGroup.diagonal d) * u' := hg
  have hh' : h = v * (permutationGL (bruhatPerm h) * GeneralLinearGroup.diagonal e) * v' := hh
  rw [← hw] at hm hh'
  generalize bruhatPerm g = w at hg' hh' hm
  have hde : d = e := eq_of_forall_prod_Iic_eq fun j ↦ Units.ext <| by
    have := hm j
    rw [hg', hh', principalMinor_permutationGL_inv_mul w d hu hu',
      principalMinor_permutationGL_inv_mul w e hv hv'] at this
    simpa using this
  refine ⟨v * u⁻¹, mul_mem hv (inv_mem hu), u'⁻¹ * v', mul_mem (inv_mem hu') hv', ?_⟩
  rw [hh', hg', hde]
  group

/-- The sum of the ranks of the lower left corners. -/
private noncomputable def rankSum (g : GL (Fin (n + 1)) F) : ℕ :=
  ∑ i, (orbitInvariant g).1 i

private theorem orbitInvariant_smul (p : N × N) (g : GL (Fin (n + 1)) F) :
    orbitInvariant (p • g) = orbitInvariant g :=
  orbitInvariant_mul_mul p.1.property (inv_mem p.2.property) g

private theorem mem_orbit_of_orbitInvariant_eq {g h : GL (Fin (n + 1)) F}
    (hgh : orbitInvariant g = orbitInvariant h) : h ∈ orbit (N × N) g := by
  obtain ⟨u, hu, u', hu', rfl⟩ := exists_eq_mul_mul_of_orbitInvariant_eq hgh
  exact ⟨(⟨u, hu⟩, ⟨u', hu'⟩⁻¹), by simp [prod_smul_def]⟩

variable [TopologicalSpace F]

/-- The antitranspose intertwines the action of `N × N` with its twist by `prodReversal`. -/
private theorem antitransposeHomeomorph_smul (p : N × N) (g : GL (Fin (n + 1)) F) :
    GeneralLinearGroup.antitransposeHomeomorph F (n + 1) (p • g) =
      prodReversal p • GeneralLinearGroup.antitransposeHomeomorph F (n + 1) g := by
  have h₁ := GeneralLinearGroup.antitransposeHomeomorph_coe_upperUnitriangularGroup p.1
  have h₂ := GeneralLinearGroup.antitransposeHomeomorph_coe_upperUnitriangularGroup p.2⁻¹
  rw [inv_inv, Subgroup.coe_inv] at h₂
  rw [prod_smul_def, prod_smul_def, GeneralLinearGroup.antitransposeHomeomorph_mul,
    GeneralLinearGroup.antitransposeHomeomorph_mul, h₁, h₂, prodReversal, map_inv,
    Subgroup.coe_inv, mul_assoc]

private theorem rankSum_antitransposeHomeomorph (g : GL (Fin (n + 1)) F) :
    rankSum (GeneralLinearGroup.antitransposeHomeomorph F (n + 1) g) = rankSum g :=
  Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)) _ _
    fun i ↦ by simp [orbitInvariant, cornerRank_antitranspose]

variable [IsTopologicalRing F]

private theorem continuousSMul_prod :
    ContinuousSMul (N × N) (GL (Fin (n + 1)) F) :=
  ⟨((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).mul continuous_snd).mul
    (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).inv⟩

variable [T1Space F]

private theorem lowerSemicontinuous_cornerRank (i j : Fin (n + 1 + 1)) :
    LowerSemicontinuous fun g : GL (Fin (n + 1)) F ↦
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).cornerRank i j := by
  simp only [cornerRank_def]
  refine lowerSemicontinuous_rank.comp (continuous_matrix fun a b ↦ ?_)
  by_cases h : i ≤ a.castSucc ∧ b.castSucc < j
  · simpa [h] using Units.continuous_val.matrix_elem a b
  · simpa [h] using continuous_const

private theorem lowerSemicontinuous_rankSum :
    LowerSemicontinuous (rankSum : GL (Fin (n + 1)) F → ℕ) :=
  lowerSemicontinuous_sum fun i _ ↦ lowerSemicontinuous_cornerRank i.1 i.2

/-- On the set where the sum of the corner ranks is `m`, each of them is locally constant, and so
the invariants of the double coset are continuous. -/
private theorem continuousOn_orbitInvariant (m : ℕ) :
    ContinuousOn (orbitInvariant : GL (Fin (n + 1)) F → _) (rankSum ⁻¹' {m}) := by
  intro g hg
  have hloc : ∀ᶠ h in nhdsWithin g (rankSum ⁻¹' {m}),
      (orbitInvariant h).1 = (orbitInvariant g).1 := by
    have h₁ : ∀ᶠ h in nhds g, ∀ i, (orbitInvariant g).1 i ≤ (orbitInvariant h).1 i :=
      Filter.eventually_all.2 fun i ↦ by
        rcases h₀ : (orbitInvariant g).1 i with _ | t
        · exact .of_forall fun h ↦ Nat.zero_le _
        · exact lowerSemicontinuous_cornerRank i.1 i.2 g t (t.lt_succ_self.trans_eq h₀.symm)
    filter_upwards [nhdsWithin_le_nhds h₁, self_mem_nhdsWithin] with h hle hh
    have := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).1 (hg.trans hh.symm)
    exact funext fun i ↦ (this i (mem_univ i)).symm
  refine ContinuousWithinAt.prodMk ?_ (continuousWithinAt_pi.2 fun j ↦ ?_)
  · exact continuousWithinAt_const.congr_of_eventuallyEq hloc rfl
  · have : Continuous fun h : GL (Fin (n + 1)) F ↦
        (((permutationGL (bruhatPerm g))⁻¹ * h : GL (Fin (n + 1)) F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F).principalMinor (Iic j) := by
      simp only [principalMinor_def]
      exact ((Units.continuous_val.comp (continuous_const.mul continuous_id)).matrix_submatrix
        _ _).matrix_det
    refine this.continuousWithinAt.congr_of_eventuallyEq (hloc.mono fun h hh ↦ ?_) rfl
    simp only [bruhatPerm_eq_of_cornerRank_eq fun i j ↦ congrFun hh (i, j)]

end Orbit

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

local notation "N" => (upperUnitriangularGroup (Fin (n + 1)) F)

attribute [local instance] unitriangularProdAction

/-- There is a diagonal matrix which contracts `N` under conjugation. -/
private theorem exists_isTopologicallyNilpotent_ratio :
    ∃ s : Fin (n + 1) → Fˣ, ∀ ⦃i j⦄, i < j →
      IsTopologicallyNilpotent ((s i * (s j)⁻¹ : Fˣ) : F) := by
  obtain ⟨x, hx, hx1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation F)
  refine ⟨fun i ↦ (Units.mk0 x hx ^ (i : ℕ))⁻¹, fun i j hij ↦
    isTopologicallyNilpotent_of_valuation_lt_one ?_⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.1 hij)
  have : (Units.mk0 x hx ^ (i : ℕ))⁻¹ * ((Units.mk0 x hx ^ (j : ℕ))⁻¹)⁻¹ =
      Units.mk0 x hx ^ (t + 1) := by
    rw [inv_inv, ht, add_assoc, pow_add _ (i : ℕ), inv_mul_cancel_left]
  rw [this, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow]
  exact pow_lt_one₀ zero_le hx1 t.succ_ne_zero

/-- An orbit of `N × N` on `GLₙ₊₁(F)` contains a point fixed by the antitranspose, unless the
character `(u, u') ↦ ψ_N(u) ψ_N(u')⁻¹` is nontrivial on a compact element of a stabilizer. -/
private theorem exists_fixed_or_exists_stabilizer {A : Type*} [CommGroup A] {ψ : AddChar F A}
    (hψ : ψ ≠ 1) (g : GL (Fin (n + 1)) F) :
    (∃ y ∈ orbit (N × N) g, GeneralLinearGroup.antitransposeHomeomorph F (n + 1) y = y) ∨
      ∃ L : OpenSubgroup (N × N), IsCompact (L : Set (N × N)) ∧
        ∃ s ∈ L, s • g = g ∧ prodChar ψ s ≠ 1 := by
  obtain ⟨w, d, u, hu, u', hu', hg⟩ := exists_eq_mul_permutationGL_mul_diagonal_mul g
  by_cases h : ∀ v v' : N,
      (v : GL (Fin (n + 1)) F) * (permutationGL w * GeneralLinearGroup.diagonal d) =
        (permutationGL w * GeneralLinearGroup.diagonal d) * (v' : GL (Fin (n + 1)) F) →
      adjacentChar ψ 1 v = adjacentChar ψ 1 v'
  · refine .inl ⟨_, ⟨(⟨u, hu⟩⁻¹, ⟨u', hu'⟩), ?_⟩, Units.ext
      ((GeneralLinearGroup.coe_antitransposeHomeomorph _).trans (antitranspose_monomial_eq hψ h))⟩
    simp [prod_smul_def, hg, mul_assoc]
  · push Not at h
    obtain ⟨v, v', hv, hne⟩ := h
    have : LocallyCompactSpace N := inferInstance
    have : NonarchimedeanGroup N :=
      IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
    -- the stabilizer of `u n u'` contains `(u v u⁻¹, u'⁻¹ v' u')`
    let s : N × N := (⟨u, hu⟩ * v * ⟨u, hu⟩⁻¹, ⟨u', hu'⟩⁻¹ * v' * ⟨u', hu'⟩)
    obtain ⟨t, ht⟩ := exists_isTopologicallyNilpotent_ratio (F := F) (n := n)
    obtain ⟨L₁, hL₁, h₁⟩ := UpperUnitriangularGroup.exists_isCompact_openSubgroup_mem ht s.1
    obtain ⟨L₂, hL₂, h₂⟩ := UpperUnitriangularGroup.exists_isCompact_openSubgroup_mem ht s.2
    refine .inr ⟨L₁.prod L₂, hL₁.prod hL₂, s, ⟨h₁, h₂⟩, ?_, ?_⟩
    · have := congrArg (· * u') hv
      simp only [mul_assoc] at this
      rw [prod_smul_def, mul_inv_eq_iff_eq_mul, hg]
      simp only [s, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left,
        mul_inv_cancel_left, this]
    · rw [prodChar_apply, Ne, div_eq_one]
      rwa [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm,
        inv_mul_cancel_comm]

/-- **The theorem of Gelfand and Kazhdan.** Let `F` be a nonarchimedean local field, `ψ` a
nontrivial additive character of `F` with values in a field `k` of characteristic
zero, and `ψ_N(u) = ψ(∑ᵢ uᵢ,ᵢ₊₁)` the corresponding character of the upper-unitriangular subgroup
`N` of `GLₙ₊₁(F)`. Let `T` be a distribution on `GLₙ₊₁(F)`, with values in a `k`-module, such that
`T(f(u⁻¹ ·)) = ψ_N(u) T(f)` and `T(f(· u)) = ψ_N(u)⁻¹ T(f)` for all `u ∈ N` and all test
functions `f`. Then `T` is invariant under the antitranspose, the reflection of a matrix in the
antidiagonal. -/
theorem apply_congrLeftₗ_antitransposeHomeomorph_eq {k M : Type*} [Field k] [CharZero k]
    [AddCommGroup M] [Module k M] {ψ : AddChar F kˣ} (hψ : ψ ≠ 1)
    {T : LocallyConstant.compactlySupported k (GL (Fin (n + 1)) F) k →ₗ[k] M}
    (hl : ∀ (u : N) f, T (compactlySupportedRep k _ _ k (u : GL (Fin (n + 1)) F) f) =
      adjacentChar ψ 1 u • T f)
    (hr : ∀ (u : N) f, T (compactlySupportedRightRep k _ k (u : GL (Fin (n + 1)) F) f) =
      (adjacentChar ψ 1 u)⁻¹ • T f)
    (f : LocallyConstant.compactlySupported k (GL (Fin (n + 1)) F) k) :
    T (LocallyConstant.compactlySupported.congrLeftₗ k k
      (GeneralLinearGroup.antitransposeHomeomorph F (n + 1)) f) = T f := by
  have : LocallyCompactSpace N := inferInstance
  have : LocallyCompactSpace (N × N) := Prod.locallyCompactSpace _ _
  have : NonarchimedeanGroup N :=
    IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  have : NonarchimedeanGroup (N × N) := inferInstance
  have hN := isClosed_upperUnitriangularGroup (Fin (n + 1)) F
  have : SigmaCompactSpace N := hN.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  have : SigmaCompactSpace (N × N) := inferInstance
  have := continuousSMul_prod (F := F) (n := n)
  have hD : eigendistributionKer (GL (Fin (n + 1)) F) (prodChar (n := n) ψ) ≤ LinearMap.ker T := by
    refine coinvariantsKer_charTwist_inv_le_iff.2 fun p f ↦ ?_
    have : compactlySupportedRep k (N × N) (GL (Fin (n + 1)) F) k p f =
        compactlySupportedRep k _ _ k (p.1 : GL (Fin (n + 1)) F)
          (compactlySupportedRightRep k _ k (p.2 : GL (Fin (n + 1)) F) f) :=
      LocallyConstant.compactlySupported.ext fun x ↦ by simp [prod_smul_def]
    rw [LinearMap.mem_ker, map_sub, map_smul, this, hl, hr, smul_smul, ← div_eq_mul_inv,
      ← prodChar_apply, Units.smul_def, sub_self]
  have h := sub_congrLeftₗ_mem_eigendistributionKer
    GeneralLinearGroup.antitransposeHomeomorph_antitransposeHomeomorph
    antitransposeHomeomorph_smul (prodChar_prodReversal ψ) lowerSemicontinuous_rankSum
    (fun g ↦ sum_le_sum fun i _ ↦ cornerRank_le _ _ _)
    (fun p g ↦ by simp only [rankSum, orbitInvariant_smul]) rankSum_antitransposeHomeomorph
    continuousOn_orbitInvariant orbitInvariant_smul (fun _ _ _ ↦ mem_orbit_of_orbitInvariant_eq)
    (exists_fixed_or_exists_stabilizer hψ) f
  have := hD h
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  exact this.symm

end LocalField

end TauCeti
