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
import TauCeti.GroupTheory.DoubleCoset.TwoSided
import TauCeti.GroupTheory.Perm.Involution
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.CornerRank
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Monomial
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DoubleCoset
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Reversal
import TauCeti.LinearAlgebra.Matrix.Rank.Continuous
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.Involution
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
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

open Finset Matrix Matrix.GeneralLinearGroup MulAction Representation ValuativeRel

namespace TauCeti

open UpperUnitriangularGroup

/-! ### The orbits of `N × N` on `GLₙ₊₁` -/

section Orbit

variable {F : Type*} [Field F] {n : ℕ} {A : Type*} [CommGroup A] {ψ : AddChar F A}

local notation "N" => (upperUnitriangularGroup (Fin (n + 1)) F)

/-- The generic character takes the value `ψ c` at the transvection `1 + c E_{i,i+1}`. -/
private theorem adjacentChar_one_transvection {i j : Fin (n + 1)} (hij : i < j)
    (h : (i : ℕ) + 1 = j) (c : F) : adjacentChar ψ 1 (transvection hij c) = ψ c := by
  obtain ⟨l, rfl⟩ : ∃ l : Fin n, l.castSucc = i := ⟨⟨i, by omega⟩, rfl⟩
  obtain rfl : l.succ = j := Fin.ext h
  rw [adjacentChar_transvection, Pi.one_apply, one_mul]

/-- Test the hypothesis of `antitranspose_monomial_eq` on the matrices `1 + y E_{i,i+1}`. -/
private theorem adjacentChar_step {w : Equiv.Perm (Fin (n + 1))} {d : Fin (n + 1) → Fˣ}
    (h : ∀ u u' : N, (u : GL (Fin (n + 1)) F) * (permutationGL w * GeneralLinearGroup.diagonal d) =
      (permutationGL w * GeneralLinearGroup.diagonal d) * (u' : GL (Fin (n + 1)) F) →
        adjacentChar ψ 1 u = adjacentChar ψ 1 u')
    {i j : Fin (n + 1)} (hij : (i : ℕ) + 1 = j) (hlt : w.symm i < w.symm j) (y : F) :
    ψ y = adjacentChar ψ 1
      (transvection hlt (((d (w.symm i))⁻¹ : Fˣ) * y * d (w.symm j))) := by
  have hij' : i < j := Fin.lt_def.2 (by omega)
  rw [← adjacentChar_one_transvection hij' hij]
  refine h _ _ ?_
  rw [coe_transvection, coe_transvection, permutationGL_mul_diagGL, eq_comm,
    ← eq_inv_mul_iff_mul_eq, ← mul_assoc, diagGL_mul_permutationGL_inv_mul_transvectionUnit_mul]
  simp only [Equiv.Perm.inv_def]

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
  have key := adjacentChar_step h hij hlt
  by_cases hadj : (w.symm i : ℕ) + 1 = w.symm j
  · refine ⟨hadj, ?_⟩
    by_contra hne
    -- otherwise `ψ` is trivial on the multiples of `1 - d'/d`, which is nonzero
    set e : F := 1 - ((d (w.symm i))⁻¹ : Fˣ) * d (w.symm j) with he
    have he0 : e ≠ 0 := fun h' ↦ hne <| Units.ext <| by
      rw [he, sub_eq_zero, eq_comm, Units.inv_mul_eq_iff_eq_mul, mul_one] at h'
      exact h'
    have := key (e⁻¹ * x)
    rw [adjacentChar_one_transvection hlt hadj, ← mul_inv_eq_one, ← AddChar.map_neg_eq_inv,
      ← AddChar.map_add_eq_mul] at this
    refine hx (Eq.trans (congrArg ψ ?_) this)
    calc x = e * (e⁻¹ * x) := (mul_inv_cancel_left₀ he0 x).symm
      _ = _ := by rw [he]; ring
  · refine absurd ((key x).trans ?_) hx
    rw [adjacentChar_apply, Finset.sum_eq_zero, AddChar.map_zero_eq_one]
    intro s _
    rw [← toAdd_adjacentHom_apply, adjacentHom_transvection, ite_eq_right, mul_zero]
    rintro h'
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
    exact hadj (by rw [h₁, h₂, Fin.val_castSucc, Fin.val_succ])

/-- Let `g = P_w diag(d)`, and suppose that `ψ_N(u) = ψ_N(u')` whenever `u g = g u'` with
`u, u' ∈ N`. Then `g` is equal to its antitranspose. -/
private theorem antitranspose_monomial_eq (hψ : ψ ≠ 1) {w : Equiv.Perm (Fin (n + 1))}
    {d : Fin (n + 1) → Fˣ}
    (h : ∀ u u' : N, (u : GL (Fin (n + 1)) F) * (permutationGL w * GeneralLinearGroup.diagonal d) =
      (permutationGL w * GeneralLinearGroup.diagonal d) * (u' : GL (Fin (n + 1)) F) →
        adjacentChar ψ 1 u = adjacentChar ψ 1 u') :
    ((permutationGL w * GeneralLinearGroup.diagonal d : GL (Fin (n + 1)) F) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F).antitranspose =
        (permutationGL w * GeneralLinearGroup.diagonal d : GL (Fin (n + 1)) F) := by
  let p : Equiv.Perm (Fin (n + 1)) := w.symm.trans Fin.revPerm
  have hpv (i : Fin (n + 1)) : p i = (w.symm i).rev := by simp [p]
  have hstep (i j : Fin (n + 1)) (hij : (i : ℕ) + 1 = j) : p i < p j ∨ (p j : ℕ) + 1 = p i := by
    rcases (w.symm.injective.ne (show i ≠ j by rintro rfl; omega)).lt_or_gt with h' | h'
    · have := (symm_add_one_eq_of_lt hψ h i j hij h').1
      simp only [hpv, Fin.val_rev]
      omega
    · exact .inl (by rwa [hpv, hpv, Fin.rev_lt_rev])
  have hp := Equiv.Perm.apply_apply_eq_of_forall_lt_or_add_one_eq hstep
  have hd := Equiv.Perm.apply_apply_eq_apply_of_forall_lt_or_add_one_eq
    (c := fun i ↦ d (w.symm i)) hstep
    fun i j hij h' ↦ (symm_add_one_eq_of_lt hψ h i j hij <| Fin.lt_def.2 <| by
      simp only [hpv, Fin.val_rev] at h'
      omega).2
  ext a b
  have hw (i j : Fin (n + 1)) : w j = i ↔ w.symm i = j := by rw [Equiv.symm_apply_eq, eq_comm]
  rw [antitranspose_apply, coe_permutationGL_mul_diagGL_apply, coe_permutationGL_mul_diagGL_apply]
  simp only [hw]
  have h₁ := hp a
  have h₂ := hd a
  simp only [hpv] at h₁ h₂
  by_cases hab : w.symm a = b
  · subst hab
    have h₃ : w.symm (w.symm a).rev = a.rev :=
      (Fin.rev_rev _).symm.trans (congrArg Fin.rev h₁)
    rw [ite_eq_left h₃, ite_eq_left rfl, ← h₂, h₃]
  · rw [ite_eq_right hab, ite_eq_right]
    intro h'
    have := hp b.rev
    simp only [hpv, h', Fin.rev_rev] at this
    exact hab (Fin.rev_injective this ▸ rfl)

/-- The action `(u, u') • g = u g u'⁻¹` of `N × N` on `GLₙ₊₁(F)`, transported from
`TauCeti.TwoSidedAct`. -/
@[instance_reducible]
private def unitriangularProdAction : MulAction (N × N) (GL (Fin (n + 1)) F) :=
  Equiv.mulAction (N × N)
    (β := TwoSidedAct (Subgroup.subtype N) (Subgroup.subtype N))
    ⟨TwoSidedAct.mk, TwoSidedAct.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

attribute [local instance] unitriangularProdAction

private theorem prod_smul_def (p : N × N) (g : GL (Fin (n + 1)) F) :
    p • g = p.1 * g * (p.2 : GL (Fin (n + 1)) F)⁻¹ :=
  -- by definition of the transported action, `p • g` is the value of `p • ⟨g⟩`
  TwoSidedAct.val_smul (φ := Subgroup.subtype N) (ψ := Subgroup.subtype N) p ⟨g⟩

/-- The character `(u, u') ↦ ψ_N(u) ψ_N(u')⁻¹` of `N × N`. -/
private def prodChar (ψ : AddChar F A) : N × N →* A :=
  (adjacentChar ψ 1).comp (MonoidHom.fst N N) / (adjacentChar ψ 1).comp (MonoidHom.snd N N)

private theorem prodChar_apply (ψ : AddChar F A) (p : N × N) :
    prodChar ψ p = adjacentChar ψ 1 p.1 / adjacentChar ψ 1 p.2 := rfl

/-- The involution `(u, u') ↦ (rev u', rev u)` of `N × N`. The antitranspose intertwines the action
of `N × N` with its twist by this involution. -/
private def prodReversal (p : N × N) : N × N :=
  (reversal F (n + 1) p.2, reversal F (n + 1) p.1)

/-- The involution of `N × N` preserves the character. -/
private theorem prodChar_prodReversal (ψ : AddChar F A) (p : N × N) :
    prodChar ψ (prodReversal p) = prodChar ψ p := by
  rw [prodChar_apply, prodChar_apply, prodReversal, adjacentChar_reversal, adjacentChar_reversal]
  simp only [Pi.one_comp, map_inv, inv_div_inv]

/-- The ranks of the lower-left blocks of `g`, and the leading principal minors of `P_w⁻¹ g` for
`g ∈ N P_w D N`. These determine the double coset of `g` modulo `N`. -/
private noncomputable def orbitInvariant (g : GL (Fin (n + 1)) F) :
    (Fin (n + 1 + 1) × Fin (n + 1 + 1) → ℕ) × (Fin (n + 1) → F) :=
  (fun i ↦ (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).cornerRank i.1 i.2,
    fun j ↦ (((permutationGL (bruhatPerm g))⁻¹ * g : GL (Fin (n + 1)) F) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F).principalMinor (Iic j))

private theorem orbitInvariant_fst (g : GL (Fin (n + 1)) F)
    (i : Fin (n + 1 + 1) × Fin (n + 1 + 1)) :
    (orbitInvariant g).1 i = (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).cornerRank i.1 i.2 := rfl

private theorem orbitInvariant_snd (g : GL (Fin (n + 1)) F) (j : Fin (n + 1)) :
    (orbitInvariant g).2 j = (((permutationGL (bruhatPerm g))⁻¹ * g : GL (Fin (n + 1)) F) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F).principalMinor (Iic j) := rfl

/-- The sum of the ranks of the lower-left blocks. -/
private noncomputable def rankSum (g : GL (Fin (n + 1)) F) : ℕ :=
  ∑ i, (orbitInvariant g).1 i

private theorem rankSum_def (g : GL (Fin (n + 1)) F) : rankSum g = ∑ i, (orbitInvariant g).1 i :=
  rfl

private theorem orbitInvariant_smul (p : N × N) (g : GL (Fin (n + 1)) F) :
    orbitInvariant (p • g) = orbitInvariant g := by
  have hu' := inv_mem p.2.property
  have hb := UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup p.1.property
  have hb' := UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu'
  rw [prod_smul_def]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · rw [orbitInvariant_fst, orbitInvariant_fst]
    exact cornerRank_mul_mul hb hb' g _ _
  · rw [orbitInvariant_snd, orbitInvariant_snd, bruhatPerm_mul_mul hb hb',
      principalMinor_bruhatPerm_inv_mul_mul_mul p.1.property hu']

private theorem mem_orbit_of_orbitInvariant_eq {g h : GL (Fin (n + 1)) F}
    (hgh : orbitInvariant g = orbitInvariant h) : h ∈ orbit (N × N) g := by
  have hc (i j : Fin (n + 1 + 1)) : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).cornerRank i j =
      (h : Matrix (Fin (n + 1)) (Fin (n + 1)) F).cornerRank i j := by
    rw [← orbitInvariant_fst g (i, j), hgh, orbitInvariant_fst]
  obtain ⟨u, hu, u', hu', rfl⟩ := exists_eq_mul_mul_of_cornerRank_eq_of_principalMinor_eq hc
    fun j ↦ by rw [← orbitInvariant_snd, hgh, orbitInvariant_snd, bruhatPerm_eq_of_cornerRank_eq hc]
  exact ⟨(⟨u, hu⟩, ⟨u', hu'⟩⁻¹), by simp [prod_smul_def]⟩

/-- The antitranspose intertwines the action of `N × N` with its twist by `prodReversal`. -/
private theorem antitranspose_smul (p : N × N) (g : GL (Fin (n + 1)) F) :
    GeneralLinearGroup.antitranspose (p • g) =
      prodReversal p • GeneralLinearGroup.antitranspose g := by
  simp only [prod_smul_def, prodReversal, GeneralLinearGroup.antitranspose_mul,
    GeneralLinearGroup.antitranspose_inv,
    UpperUnitriangularGroup.antitranspose_coe, map_inv, Subgroup.coe_inv, inv_inv, mul_assoc]

private theorem rankSum_antitranspose (g : GL (Fin (n + 1)) F) :
    rankSum (GeneralLinearGroup.antitranspose g) = rankSum g := by
  rw [rankSum_def, rankSum_def]
  exact Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)) _ _
    fun i ↦ by simp [orbitInvariant_fst]

variable [TopologicalSpace F] [IsTopologicalRing F]

private theorem continuousSMul_prod :
    ContinuousSMul (N × N) (GL (Fin (n + 1)) F) where
  continuous_smul := by
    simp only [prod_smul_def]
    exact ((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).mul continuous_snd).mul
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).inv

variable [T1Space F]

private theorem lowerSemicontinuous_orbitInvariant_fst (i : Fin (n + 1 + 1) × Fin (n + 1 + 1)) :
    LowerSemicontinuous fun g : GL (Fin (n + 1)) F ↦ (orbitInvariant g).1 i := by
  simp only [orbitInvariant_fst]
  exact (lowerSemicontinuous_cornerRank i.1 i.2).comp Units.continuous_val

private theorem lowerSemicontinuous_rankSum :
    LowerSemicontinuous (rankSum : GL (Fin (n + 1)) F → ℕ) := by
  simp only [funext rankSum_def]
  exact lowerSemicontinuous_sum fun i _ ↦ lowerSemicontinuous_orbitInvariant_fst i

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
        · exact lowerSemicontinuous_orbitInvariant_fst i g t (t.lt_succ_self.trans_eq h₀.symm)
    filter_upwards [nhdsWithin_le_nhds h₁, self_mem_nhdsWithin] with h hle hh
    have hsum : rankSum g = rankSum h := hg.trans hh.symm
    rw [rankSum_def, rankSum_def] at hsum
    have := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).1 hsum
    exact funext fun i ↦ (this i (mem_univ i)).symm
  refine continuousWithinAt_prod_iff.2 ⟨?_, continuousWithinAt_pi.2 fun j ↦ ?_⟩
  · exact continuousWithinAt_const.congr_of_eventuallyEq hloc rfl
  · have : Continuous fun h : GL (Fin (n + 1)) F ↦
        (((permutationGL (bruhatPerm g))⁻¹ * h : GL (Fin (n + 1)) F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F).principalMinor (Iic j) := by
      simp only [principalMinor_def]
      exact ((Units.continuous_val.comp (continuous_const.mul continuous_id)).matrix_submatrix
        _ _).matrix_det
    refine this.continuousWithinAt.congr_of_eventuallyEq (hloc.mono fun h hh ↦ ?_)
      (orbitInvariant_snd g j)
    have hc (i j : Fin (n + 1 + 1)) : (h : Matrix (Fin (n + 1)) (Fin (n + 1)) F).cornerRank i j =
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).cornerRank i j := by
      rw [← orbitInvariant_fst h (i, j), hh, orbitInvariant_fst]
    exact (orbitInvariant_snd h j).trans (by rw [bruhatPerm_eq_of_cornerRank_eq hc])

end Orbit

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

local notation "N" => (upperUnitriangularGroup (Fin (n + 1)) F)

attribute [local instance] unitriangularProdAction

/-- An orbit of `N × N` on `GLₙ₊₁(F)` contains a point fixed by the antitranspose, unless the
character `(u, u') ↦ ψ_N(u) ψ_N(u')⁻¹` is nontrivial on a compact element of a stabilizer. -/
private theorem exists_fixed_or_exists_stabilizer {A : Type*} [CommGroup A] {ψ : AddChar F A}
    (hψ : ψ ≠ 1) (g : GL (Fin (n + 1)) F) :
    (∃ y ∈ orbit (N × N) g, GeneralLinearGroup.antitranspose y = y) ∨
      ∃ L : CompactOpenSubgroup (N × N), ∃ s ∈ L, s • g = g ∧ prodChar ψ s ≠ 1 := by
  obtain ⟨w, d, u, hu, u', hu', hg⟩ := exists_eq_mul_permutationGL_mul_diagGL_mul g
  by_cases h : ∀ v v' : N,
      (v : GL (Fin (n + 1)) F) * (permutationGL w * GeneralLinearGroup.diagonal d) =
        (permutationGL w * GeneralLinearGroup.diagonal d) * (v' : GL (Fin (n + 1)) F) →
      adjacentChar ψ 1 v = adjacentChar ψ 1 v'
  · refine .inl ⟨_, ⟨(⟨u, hu⟩⁻¹, ⟨u', hu'⟩), ?_⟩, Units.ext
      ((GeneralLinearGroup.coe_antitranspose _).trans (antitranspose_monomial_eq hψ h))⟩
    simp [prod_smul_def, hg, mul_assoc]
  · push Not at h
    obtain ⟨v, v', hv, hne⟩ := h
    have : LocallyCompactSpace N := inferInstance
    have : NonarchimedeanGroup N :=
      IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
    -- if `g = u g₀ u'` with `v g₀ = g₀ v'`, then the stabilizer of `g` contains
    -- `(u v u⁻¹, u'⁻¹ v' u')`
    let s : N × N := (⟨u, hu⟩ * v * ⟨u, hu⟩⁻¹, ⟨u', hu'⟩⁻¹ * v' * ⟨u', hu'⟩)
    obtain ⟨x, hx, hx1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation F)
    have hx' : IsTopologicallyNilpotent (Units.mk0 x hx : F) :=
      isTopologicallyNilpotent_of_valuation_lt_one hx1
    obtain ⟨t, ht⟩ := hx'.exists_forall_lt_isTopologicallyNilpotent_mul_inv (ι := Fin (n + 1))
    obtain ⟨L₁, h₁⟩ := UpperUnitriangularGroup.exists_mem_compactOpenSubgroup ht s.1
    obtain ⟨L₂, h₂⟩ := UpperUnitriangularGroup.exists_mem_compactOpenSubgroup ht s.2
    refine .inr ⟨⟨L₁.toOpenSubgroup.prod L₂.toOpenSubgroup, L₁.isCompact.prod L₂.isCompact⟩, s,
      ⟨h₁, h₂⟩, ?_, ?_⟩
    · have := congrArg (· * u') hv
      simp only [mul_assoc] at this
      rw [prod_smul_def, mul_inv_eq_iff_eq_mul, hg]
      simp only [s, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left,
        mul_inv_cancel_left, this]
    · -- the character does not see the conjugations by `u` and `u'`
      rw [prodChar_apply, Ne, div_eq_one]
      simpa only [s, map_mul, map_inv, mul_inv_cancel_comm, inv_mul_cancel_comm] using hne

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
    refine eigendistributionKer_le_ker_iff.2 fun p f ↦ ?_
    have : compactlySupportedRep k (N × N) (GL (Fin (n + 1)) F) k p f =
        compactlySupportedRep k _ _ k (p.1 : GL (Fin (n + 1)) F)
          (compactlySupportedRightRep k _ k (p.2 : GL (Fin (n + 1)) F) f) :=
      LocallyConstant.compactlySupported.ext fun x ↦ by simp [prod_smul_def]
    rw [this, hl, hr, smul_smul, ← div_eq_mul_inv, ← prodChar_apply]
  have h := sub_congrLeftₗ_mem_eigendistributionKer
    (τ := GeneralLinearGroup.antitransposeHomeomorph F (n + 1)) (θ := prodReversal)
    (by simp) (by simpa using antitranspose_smul) (prodChar_prodReversal ψ)
    lowerSemicontinuous_rankSum
    (fun g ↦ (rankSum_def g).trans_le (sum_le_sum fun i _ ↦
      (orbitInvariant_fst g i).trans_le (cornerRank_le_width _ _ _)))
    (fun p g ↦ by simp only [rankSum_def, orbitInvariant_smul])
    (by simpa using rankSum_antitranspose)
    continuousOn_orbitInvariant orbitInvariant_smul (fun _ _ _ ↦ mem_orbit_of_orbitInvariant_eq)
    (by simpa using exists_fixed_or_exists_stabilizer hψ) f
  have := hD h
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  exact this.symm

end LocalField

end TauCeti
