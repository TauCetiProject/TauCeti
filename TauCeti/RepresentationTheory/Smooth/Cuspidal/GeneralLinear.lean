/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.ModCenter
import TauCeti.RepresentationTheory.Smooth.Jacquet.CartanDecomposition
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Quasi-cuspidal representations of `GLₙ` are compact modulo the centre

Let `F` be a nonarchimedean local field, `A` a commutative ring, and `V` a quasi-cuspidal
representation of `GLₙ(F)` over `A`: a smooth representation all of whose proper Jacquet modules are
zero. This file proves that `V` is compact modulo the centre: the matrix coefficients of `V` are
supported in sets that are compact modulo the centre. More precisely, let `K` be an open subgroup
and `V(K)` the span of the vectors `k w - w` with `k ∈ K`. Then for every vector `v` the vector
`ρ(g) v` lies in `V(K)` for all `g` outside a set that is compact modulo the centre. If `K` is
compact of pro-order invertible in `A`, then `V(K)` is the kernel of the averaging projector `e_K`
onto `V^K`, so the function `g ↦ e_K (ρ(g) v)` is supported in a set that is compact modulo the
centre.

This is the forward implication of Harish-Chandra's theorem for the group `GLₙ`. The proof applies
`Representation.exists_isCompact_forall_apply_mem_coinvariantsKer` to the Cartan decomposition of
`GLₙ(F)` with antitone exponents and to the fundamental cocharacters `diag(ϖ, …, ϖ, 1, …, 1)`. It
uses only the vanishing of the Jacquet modules for the maximal standard parabolic subgroups, and no
condition on the residue characteristic of `F`.

## Main results

In the namespace `Representation`:

* `exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinearGroup`: the statement on the
  vectors `ρ(g) v` for a representation of the group of invertible matrices whose Jacquet modules
  for the maximal standard parabolic subgroups are zero.
* `IsQuasiCuspidal.exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinear`: the same for
  quasi-cuspidal representations.
* `IsQuasiCuspidal.isCompact_closure_image_support_smoothAverage_generalLinear`: the statement on
  the averages `e_K (ρ(g) v)`.
* `IsQuasiCuspidal.hasCompactMatrixCoefficientsModCenter_generalLinear`: quasi-cuspidal
  representations of `GLₙ` are compact modulo the centre.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter II, §1.3, Theorem 11, pp. 34–37.
-/

public section

open Filter Function Matrix Set TauCeti TauCeti.GeneralLinear Topology ValuativeRel
open scoped Pointwise TauCeti.PointTopology

universe u

namespace Representation

/-! ### Exponents -/

section Exponents

variable {n : ℕ}

/-- The exponents of the fundamental cocharacter `t ↦ diag(t, …, t, 1, …, 1)` with `i` entries
`t`. -/
private def stepExponent (i j : Fin n) : ℤ := if j < i then 1 else 0

/-- The exponents of a fundamental cocharacter are antitone. -/
private theorem antitone_stepExponent (i : Fin n) : Antitone (stepExponent i) := fun j j' hj ↦ by
  simp only [stepExponent]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (hj.trans_lt h₁) h₂
  · exact zero_le_one
  · exact le_rfl

/-- An antitone exponent vector from which no `k • stepExponent i`, `i ≠ 0`, can be split off is, up
to a constant, bounded in terms of `k`. -/
private theorem exists_forall_sub_mem_Icc {a : Fin n → ℤ} (ha : Antitone a) {k : ℕ}
    (h : ∀ i : Fin n, 0 < (i : ℕ) → ∀ s, Antitone s → a ≠ s + k • stepExponent i) :
    ∃ c : ℤ, ∀ j, a j - c ∈ Icc (0 : ℤ) (n * k) := by
  obtain _ | n := n
  · exact ⟨0, fun j ↦ j.elim0⟩
  -- Consecutive entries differ by at most `k`: otherwise the step between them splits off.
  have hstep (m : ℕ) (hm : m + 1 < n + 1) :
      a ⟨m, m.lt_succ_self.trans hm⟩ - a ⟨m + 1, hm⟩ ≤ k := by
    by_contra! hlt
    refine h ⟨m + 1, hm⟩ m.succ_pos (a - k • stepExponent ⟨m + 1, hm⟩) (fun j j' hj ↦ ?_)
      (sub_add_cancel _ _).symm
    have h₀ := ha hj
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
    simp only [stepExponent, Fin.lt_def, nsmul_eq_mul]
    split_ifs with h₁ h₂ h₂
    · simpa using h₀
    · exact absurd (lt_of_le_of_lt (Fin.le_def.1 hj) h₁) h₂
    · have h₃ := ha (a := j) (b := ⟨m, m.lt_succ_self.trans hm⟩) (Nat.lt_succ_iff.1 h₂)
      have h₄ := ha (a := ⟨m + 1, hm⟩) (b := j') (not_lt.1 h₁)
      linarith
    · simpa using h₀
  have hsum (m : ℕ) (hm : m < n + 1) : a 0 - a ⟨m, hm⟩ ≤ m * k := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := ih (m.lt_succ_self.trans hm)
      have := hstep m hm
      push_cast
      linarith
  refine ⟨a (Fin.last n), fun j ↦ ⟨sub_nonneg.2 (ha (Fin.le_last j)), ?_⟩⟩
  have h₁ := hsum n n.lt_succ_self
  have h₂ := ha (Fin.zero_le j)
  push_cast
  rw [Fin.last]
  linarith

end Exponents

/-! ### Representations of `GLₙ(F)` -/

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- The Cartan decomposition with antitone exponents. It is the decomposition of `g⁻¹` with monotone
exponents, inverted. -/
private theorem exists_antitone_eq_mul_blockCocharacter_mul {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)
    {π : Fˣ} (hπ : algebraMap 𝒪[F] F ϖ = π) (g : GL (Fin n) F) :
    ∃ k ∈ (GeneralLinearGroup.map (n := Fin n) (algebraMap 𝒪[F] F)).range, ∃ a : Fin n → ℤ,
      Antitone a ∧ ∃ k' ∈ (GeneralLinearGroup.map (n := Fin n) (algebraMap 𝒪[F] F)).range,
        g = k * blockCocharacter id π a * k' := by
  obtain ⟨a, ha, h⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow hϖ hπ g⁻¹
  obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.1 h
  refine ⟨y⁻¹, inv_mem hy, -a, ha.neg, x⁻¹, inv_mem hx, ?_⟩
  rw [blockCocharacter_neg, blockCocharacter_def, ← inv_inv g, hxy]
  simp only [id, _root_.mul_inv_rev, mul_assoc]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The antitone cocharacters from which no `k`-th power of a fundamental cocharacter can be split
off lie in the product of a finite set and the centre. -/
private theorem exists_isCompact_forall_mem_mul_center {π : Fˣ} (k : ℕ) :
    ∃ C : Set (GL (Fin n) F), IsCompact C ∧ ∀ a : Fin n → ℤ, Antitone a →
      (∀ i : Fin n, 0 < (i : ℕ) → ∀ s, Antitone s → a ≠ s + k • stepExponent i) →
        blockCocharacter id π a ∈ C * (Subgroup.center (GL (Fin n) F) : Set (GL (Fin n) F)) := by
  refine ⟨blockCocharacter id π '' Set.univ.pi fun _ ↦ Icc (0 : ℤ) (n * k),
    ((Set.Finite.pi fun _ ↦ finite_Icc _ _).image _).isCompact, fun a ha h ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_forall_sub_mem_Icc ha h
  refine ⟨_, mem_image_of_mem _ (x := a - fun _ ↦ c) fun j _ ↦ hc j,
    blockCocharacter id π fun _ ↦ c, ?_, ?_⟩
  · rw [blockCocharacter_const]
    exact scalar_mem_center _
  · simp only [← blockCocharacter_add, sub_add_cancel]

/-- Powers of a fundamental cocharacter, multiplied by any antitone cocharacter, contract the
unipotent radical of the corresponding maximal standard parabolic subgroup, uniformly in the
antitone cocharacter. -/
private theorem eventually_forall_blockCocharacter_mul_pow_mul_mul_inv_mem {ϖ : 𝒪[F]}
    (hϖ : Irreducible ϖ) {π : Fˣ} (hπ : algebraMap 𝒪[F] F ϖ = π) (i : Fin n)
    {u : GL (Fin n) F} (hu : u ∈ unitriangularSubgroup (fun j ↦ decide (i ≤ j)) F)
    {U : Set (GL (Fin n) F)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ k : ℕ in atTop, ∀ a : Fin n → ℤ, Antitone a →
      blockCocharacter id π a * blockCocharacter id π (stepExponent i) ^ k * u *
        (blockCocharacter id π a * blockCocharacter id π (stepExponent i) ^ k)⁻¹ ∈ U := by
  have hpow : Tendsto (fun m : ℕ ↦ (π : F) ^ m) atTop (𝓝 0) := by
    simpa [IsTopologicallyNilpotent, ← hπ, Algebra.algebraMap_ofSubsemiring_apply] using
      hϖ.isTopologicallyNilpotent_coe
  have h := (tendsto_diagonal_mul_mul_inv_of_mem_unitriangularSubgroup
    (l := (atTop : Filter ℕ) ×ˢ 𝓟 {a : Fin n → ℤ | Antitone a})
    (s := fun x j ↦ π ^ (x.2 + x.1 • stepExponent i) j) (fun j j' hj ↦ ?_) hu).eventually hU
  · filter_upwards [eventually_prod_principal_iff.1 h] with k hk a ha
    rw [← blockCocharacter_nsmul, ← blockCocharacter_add, blockCocharacter_def]
    exact hk a ha
  -- For `j < i ≤ j'` the exponent of the ratio is at least `k`.
  obtain ⟨h₁, h₂⟩ := Bool.lt_iff.1 hj
  have h₁ : j < i := not_le.1 (of_decide_eq_false h₁)
  have h₂ : i ≤ j' := of_decide_eq_true h₂
  have hle : ∀ᶠ x : ℕ × (Fin n → ℤ) in atTop ×ˢ 𝓟 {a | Antitone a},
      (x.1 : ℤ) ≤ x.2 j - x.2 j' + x.1 :=
    eventually_prod_principal_iff.2 <| .of_forall fun k a ha ↦
      le_add_of_nonneg_left (sub_nonneg.2 (ha (h₁.trans_le h₂).le))
  refine (hpow.comp (tendsto_atTop_mono' _ (hle.mono fun x hx ↦
    (Int.le_toNat (x.1.cast_nonneg.trans hx)).2 hx) tendsto_fst)).congr' (hle.mono fun x hx ↦ ?_)
  beta_reduce
  rw [Function.comp_apply, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    Int.toNat_of_nonneg (x.1.cast_nonneg.trans hx), ← _root_.zpow_neg, ← _root_.zpow_add]
  congr 2
  simp [stepExponent, h₁, h₂.not_gt]
  ring

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]

/-- **Harish-Chandra's theorem for `GLₙ(F)`, by coordinates.** Let `F` be a nonarchimedean local
field and `ρ` a smooth representation of `GLₙ(F)`. Suppose that `V_N = 0` for the unipotent radical
`N` of each maximal standard parabolic subgroup, the block upper triangular matrices with two blocks
`{j | j < i}` and `{j | i ≤ j}` for some `i ≠ 0`. Then for every open subgroup `K` and every vector
`v`, the vector `ρ(g) v` lies in the span of the vectors `k w - w` with `k ∈ K` for all `g` outside
the product of a compact set and the centre. -/
theorem exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinearGroup
    {ρ : Representation A (GL (Fin n) F) V} [IsSmooth ρ]
    (h : ∀ i : Fin n, 0 < (i : ℕ) → Coinvariants.ker
      (ρ.comp (unitriangularSubgroup (fun j ↦ decide (i ≤ j)) F).subtype) = ⊤)
    (K : OpenSubgroup (GL (Fin n) F)) (v : V) :
    ∃ C : Set (GL (Fin n) F), IsCompact C ∧
      ∀ g ∉ C * (Subgroup.center (GL (Fin n) F) : Set (GL (Fin n) F)),
        ρ g v ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨π, hπ⟩ : ∃ π : Fˣ, algebraMap 𝒪[F] F ϖ = π :=
    ⟨Units.mk0 _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective 𝒪[F] F)).2 hϖ.ne_zero),
      rfl⟩
  refine exists_isCompact_forall_apply_mem_coinvariantsKer
    (K₀ := (GeneralLinearGroup.map (n := Fin n) (algebraMap 𝒪[F] F)).range)
    (T := blockCocharacter id π '' {a | Antitone a})
    (a := fun i : {i : Fin n // 0 < (i : ℕ)} ↦ blockCocharacter id π (stepExponent i.val))
    (isCompact_iff_compactSpace.2 (HeckeRing.GLn.compactSpace_integralGL_integer F (Fin n)))
    (fun g ↦
      let ⟨k, hk, a, ha, k', hk', hg⟩ := exists_antitone_eq_mul_blockCocharacter_mul hϖ hπ g
      ⟨k, hk, _, ⟨a, ha, rfl⟩, k', hk', hg⟩)
    (fun i _ hu U hU ↦ ?_) (fun k ↦ ?_) (fun i ↦ h i.val i.property) K v
  · filter_upwards [eventually_forall_blockCocharacter_mul_pow_mul_mul_inv_mem hϖ hπ i.val hu hU]
      with k hk
    exact forall_mem_image.2 hk
  · obtain ⟨C, hC, h⟩ := exists_isCompact_forall_mem_mul_center (n := n) (π := π) k
    refine ⟨C, hC, forall_mem_image.2 fun a ha hne ↦ h a ha fun i hi s hs has ↦
      hne ⟨i, hi⟩ _ (mem_image_of_mem _ hs) ?_⟩
    rw [← blockCocharacter_nsmul, ← blockCocharacter_add, has]

end LocalField

/-! ### Quasi-cuspidal representations of `GLₙ` -/

section Points

variable {F : Type u} [Field F] {n : ℕ}

/-- The parabolic subgroup attached to a fundamental cocharacter is proper. -/
private theorem weightParabolicDefiningHopfIdeal_stepExponent_ne_bot {i : Fin n}
    (hi : 0 < (i : ℕ)) : weightParabolicDefiningHopfIdeal F (stepExponent i) ≠ ⊥ := by
  intro h
  -- The elementary matrix with a nonzero entry in position `(i, 0)` is not in the subgroup.
  let j : Fin n := ⟨0, hi.trans i.isLt⟩
  have hij : i ≠ j := Fin.ne_of_val_ne hi.ne'
  have hmem := (mem_weightParabolicDefiningPointsSubgroup_iff_blockTriangular F (stepExponent i)
    ((pointsMulEquiv (R := F) (A := F) n).symm (transvectionUnit hij 1))).1 <| by
      rw [h, CommHopfAlgCat.quotientPointsSubgroup_bot]
      exact Subgroup.mem_top _
  have hlt : stepExponent i i < stepExponent i j := by
    simp [stepExponent, j, Fin.lt_def, hi]
  simpa [hij] using hmem (OrderDual.toDual_lt_toDual.2 hlt)

variable [TopologicalSpace F] {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  {ρ : Representation A
    (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F)) V}

/-- For a quasi-cuspidal representation of `GLₙ`, read as a representation of the group of
invertible matrices, the vectors `u v - v` with `u` in the unipotent radical of a maximal standard
parabolic subgroup span the whole space. -/
theorem IsQuasiCuspidal.coinvariantsKer_unitriangularSubgroup_eq_top [IsQuasiCuspidal ρ]
    {i : Fin n} (hi : 0 < (i : ℕ)) :
    Coinvariants.ker ((ρ.comp (pointsMulEquiv (R := F) (A := F) n).symm.toMonoidHom).comp
      (unitriangularSubgroup (fun j ↦ decide (i ≤ j)) F).subtype) = ⊤ := by
  have h := IsQuasiCuspidal.coinvariantsKer_eq_top (ρ := ρ)
    (isParabolic_weightParabolicDefiningHopfIdeal F (stepExponent i))
    (weightParabolicDefiningHopfIdeal_stepExponent_ne_bot hi)
  rw [HopfIdeal.unipotentRadicalPoints, unipotentRadical_weightParabolicDefiningHopfIdeal] at h
  rw [eq_top_iff, ← h]
  -- The matrix of a rational point of the unipotent radical is block unitriangular.
  let ψ : CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra F n)
      (weightUnipotentDefiningHopfIdeal F (stepExponent i)) (CommAlgCat.of F F) →*
        unitriangularSubgroup (fun j ↦ decide (i ≤ j)) F :=
    ((pointsMulEquiv (R := F) (A := F) n).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _
      fun g ↦ by
        have hg := (mem_weightUnipotentDefiningPointsSubgroup_iff F (stepExponent i) g.val).1
          g.property
        refine (mem_unitriangularSubgroup _).2 (blockUnitriangular_iff.2
          ⟨fun j j' hj ↦ ?_, fun j j' hj ↦ hg j j' ?_⟩)
        · have hne : j ≠ j' := by rintro rfl; exact lt_irrefl _ hj
          rw [← Matrix.one_apply_ne (α := F) hne]
          refine hg j j' ?_
          have h₁ : ¬ j < i := not_lt.2 (of_decide_eq_true (Bool.lt_iff.1 hj).2)
          rw [stepExponent, ite_eq_right h₁, stepExponent]
          split_ifs <;> simp
        · have h₁ : j < i ↔ j' < i := by simpa using (decide_eq_decide.1 hj).not
          simp only [stepExponent, h₁, le_refl]
  convert coinvariantsKer_comp_le _ ψ using 2
  ext g v
  simp [ψ]

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- **Harish-Chandra's theorem for `GLₙ`.** Let `F` be a nonarchimedean local field and `ρ` a
quasi-cuspidal representation of `GLₙ(F)`. Then for every open subgroup `K` and every vector `v`,
the vector `ρ(g) v` lies in the span of the vectors `k w - w` with `k ∈ K` for all `g` outside the
product of a compact set and the centre. -/
theorem IsQuasiCuspidal.exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinear
    [IsQuasiCuspidal ρ]
    (K : OpenSubgroup
      (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F))) (v : V) :
    ∃ C : Set (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F)),
      IsCompact C ∧ ∀ g ∉ C * (Subgroup.center
        (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F)) : Set _),
        ρ g v ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype) := by
  let e := pointsContinuousMulEquiv (k := F) (R := F) n
  -- The representation of the matrix group, and the image of `K` in that group.
  obtain ⟨σ, hσ⟩ : ∃ σ : Representation A (GL (Fin n) F) V,
      σ = ρ.comp (pointsMulEquiv n).symm.toMonoidHom := ⟨_, rfl⟩
  have hσe (g) : σ (e g) = ρ g := by simp [hσ, e]
  have : IsSmooth σ := hσ ▸ .comp (e.symm.continuous.congr fun M ↦ by simp [e])
  let K' : OpenSubgroup (GL (Fin n) F) :=
    ⟨K.toSubgroup.map (MulEquivClass.toMulEquiv e).toMonoidHom,
      e.toHomeomorph.isOpenMap _ K.isOpen⟩
  let f : K ≃ₜ* K' := e.subgroupMap K.toSubgroup
  have hker : Coinvariants.ker (ρ.comp K.toSubgroup.subtype) =
      Coinvariants.ker (σ.comp K'.toSubgroup.subtype) := by
    rw [← coinvariantsKer_comp_of_surjective (σ.comp K'.toSubgroup.subtype)
      (MulEquivClass.toMulEquiv f).toMonoidHom f.surjective]
    refine congrArg _ (MonoidHom.ext fun k ↦ ?_)
    exact ((congrArg σ (ContinuousMulEquiv.coe_subgroupMap_apply e _ k)).trans (hσe k)).symm
  obtain ⟨C, hC, h⟩ := exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinearGroup
    (ρ := σ) (fun i hi ↦ hσ ▸ coinvariantsKer_unitriangularSubgroup_eq_top hi) K' v
  refine ⟨e.symm '' C, hC.image e.symm.continuous, fun g hg ↦ ?_⟩
  rw [hker, ← hσe]
  refine h _ fun ⟨c, hc, z, hz, hcz⟩ ↦ hg ⟨e.symm c, mem_image_of_mem _ hc, e.symm z,
    Subgroup.mem_center_iff.2 fun x ↦ ?_, ?_⟩
  · apply e.injective
    simpa using Subgroup.mem_center_iff.1 hz (e x)
  · apply e.injective
    simpa using hcz

/-- **Averages of quasi-cuspidal representations of `GLₙ`.** Let `F` be a nonarchimedean local field
and `ρ` a quasi-cuspidal representation of `GLₙ(F)`. For every compact open subgroup `K` of
invertible pro-order and every vector `v`, the function `g ↦ e_K (ρ(g) v)` is supported in a set
that is relatively compact modulo the centre. -/
theorem IsQuasiCuspidal.isCompact_closure_image_support_smoothAverage_generalLinear
    [IsQuasiCuspidal ρ]
    (K : OpenSubgroup
      (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F)))
    [CompactSpace K] (hK : HasUnitProOrder A K) (v : V) :
    IsCompact (closure ((QuotientGroup.mk : _ → _ ⧸ Subgroup.center
      (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F n) →ₐ[F] F))) ''
        support fun g ↦ smoothAverage (ρ.comp K.toSubgroup.subtype) hK (ρ g v))) := by
  obtain ⟨C, hC, h⟩ :=
    IsQuasiCuspidal.exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinear (ρ := ρ) K v
  refine QuotientGroup.isCompact_closure_image_mk_of_subset_mul hC fun g ↦
    not_imp_comm.1 fun hg ↦ ?_
  beta_reduce
  rw [← LinearMap.mem_ker, ker_smoothAverage]
  exact h g hg

/-- **Quasi-cuspidal representations of `GLₙ` are compact modulo the centre**: over a nonarchimedean
local field, the matrix coefficients of a quasi-cuspidal representation are supported in sets that
are compact modulo the centre. -/
theorem IsQuasiCuspidal.hasCompactMatrixCoefficientsModCenter_generalLinear
    [IsQuasiCuspidal ρ] : HasCompactMatrixCoefficientsModCenter ρ :=
  .of_forall_apply_mem_coinvariantsKer
    IsQuasiCuspidal.exists_isCompact_forall_apply_mem_coinvariantsKer_generalLinear

end Points

end Representation
