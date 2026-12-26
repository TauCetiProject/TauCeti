/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.Algebra.Module.Lattice.GaloisStable.Equiv
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Action
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.FieldTheory.Galois.AxSen
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.NormalizedTrace
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.NumberTheory.Padics.Complex.DeRhamInvariants
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.Unramified.TateTwist
import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Invariants

/-!
# Galois-stable `B_dR⁺`-lattices over the completed maximal unramified extension

Let `ℚ_p^{ur}` be the maximal unramified extension of `ℚ_p` inside `PadicAlgCl p`, `M` a finite
extension of `ℚ_p^{ur}`, and `G_M = Gal(PadicAlgCl p / M)`. For example, `M = K ℚ_p^{ur}` for a
finite extension `K` of `ℚ_p`, and then `G_M` is the inertia group of `K`. This file computes the
`G_M`-invariants of `B_dR⁺`, and those of `B_dR` modulo `B_dR⁺`-submodules, and deduces that
`G_M`-stable `B_dR⁺`-lattices are the same as filtrations.

By the Ax–Sen–Tate theorem the `G_M`-invariants of `ℂ_p` are the completion of `M`, the closure of
`M` in `ℂ_p`. In contrast to finite extensions of `ℚ_p`, this field is not contained in
`PadicAlgCl p`, so its elements have to be lifted to `B_dR⁺` in a different way. For
`M = ℚ_p^{ur}`, the Frobenius is surjective modulo `p` on the invariants of `𝓞_ℂ_[p]`, so these lift
to invariants of `A_inf` (`WittVector.exists_smul_eq_and_fontaineTheta_eq`). In general, the
invariants of `ℂ_p` are the span of `M` over the completion of `ℚ_p^{ur}`, and `M` lifts since
`PadicAlgCl p` does. Together with Tate's theorem that `ℂ_p(i)` has no nonzero `G_M`-invariants for
`i ≠ 0`, this determines the invariants of `B_dR⁺` and of the quotients of `B_dR`.

## Main definitions

* `TauCeti.PadicComplexInt.fixedPointsBDeRhamPlusEquiv`: the residue map identifies the
  `G_M`-invariants of `B_dR⁺` with those of `ℂ_p`.
* `TauCeti.PadicComplexInt.bDeRhamLatticeOfTypeEquiv`: the bijection between `G_M`-stable
  `B_dR⁺`-lattices with elementary divisors `-wⱼ` in `B_dR ⊗[L] D` and filtrations of `D` of type
  `w`, for `L` the field of `G_M`-invariants of `B_dR⁺`.

## Main results

* `PadicAlgCl.exists_norm_sub_pow_le`: integral elements of `ℚ_p^{ur}` are `p`-th powers modulo `p`.
* `TauCeti.PadicComplexInt.exists_dvd_sub_pow`: the Frobenius is surjective modulo `p` on the
  elements of `𝓞_ℂ_[p]` fixed by `Gal(PadicAlgCl p / ℚ_p^{ur})`.
* `TauCeti.PadicComplexInt.mem_span_fixedPoints_of_forall_smul_eq`: the `G_M`-invariants of `ℂ_p`
  lie in the span of `M` over the completion of `ℚ_p^{ur}`.
* `TauCeti.PadicComplexInt.exists_smul_eq_and_bDeRhamPlusResidue_eq`: the `G_M`-invariants of `ℂ_p`
  lift to `G_M`-invariants of `B_dR⁺`.
* `TauCeti.PadicComplexInt.exists_sub_algebraMap_mem_of_forall_smul_sub_mem`: `G_M`-invariant
  classes of `B_dR` modulo a `B_dR⁺`-submodule come from `G_M`-invariants of `B_dR⁺`.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 19.4.2.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §1.5.
-/

public section

open IntermediateField _root_.PadicComplex

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [hp : Fact p.Prime]

local notation "U" => maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)
local notation "O" => 𝓞_ℂ_[p]

/-- **Approximate `p`-th roots in `ℚ_p^{ur}`.** Every integral element of `ℚ_p^{ur}` is congruent
modulo `p` to the `p`-th power of an integral element. Indeed it is congruent to `0` or to a root of
unity of order prime to `p`, and `p` generates the maximal ideal of the integers of `ℚ_p^{ur}`. -/
theorem _root_.PadicAlgCl.exists_norm_sub_pow_le {u : PadicAlgCl p} (hu : u ∈ U) (hu1 : ‖u‖ ≤ 1) :
    ∃ y ∈ U, ‖y‖ ≤ 1 ∧ ‖u - y ^ p‖ ≤ (p : ℝ)⁻¹ := by
  have key {v : PadicAlgCl p} (hv : v ∈ U) (hv1 : ‖v‖ < 1) : ‖v‖ ≤ (p : ℝ)⁻¹ := by
    obtain ⟨f, -, hv⟩ := mem_maximalUnramifiedExtension_iff.mp hv
    exact PadicAlgCl.norm_le_inv_of_mem_unramifiedExtension hv hv1
  rcases hu1.lt_or_eq with hu1 | hu1
  · exact ⟨0, zero_mem _, by simp, by simpa [hp.out.ne_zero] using key hu hu1⟩
  obtain ⟨m, ζ, hm, hζ, hζ1, hlt⟩ := PadicAlgCl.exists_rootOfUnity_norm_sub_lt_one one_ne_zero hu1
  rw [pow_one] at hζ
  have hζU : ζ ∈ U := mem_maximalUnramifiedExtension_of_pow_natCard_pow_sub_one_eq_one hm
    (by rwa [Padic.natCard_residueField])
  refine ⟨ζ ^ p ^ (m - 1), pow_mem hζU _, by rw [norm_pow, hζ1, one_pow], ?_⟩
  rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm),
    pow_eq_self_of_pow_sub_one_eq_one (pow_ne_zero m hp.out.ne_zero) hζ]
  exact key (sub_mem hu hζU) hlt

/-- **The Frobenius modulo `p` on invariants.** Every element of `𝓞_ℂ_[p]` fixed by
`Gal(PadicAlgCl p / ℚ_p^{ur})` is congruent modulo `p` to the `p`-th power of such an element. -/
theorem exists_dvd_sub_pow {x : O} (hx : ∀ σ : PadicAlgCl p ≃ₐ[U] PadicAlgCl p, σ • x = x) :
    ∃ y : O, (∀ σ : PadicAlgCl p ≃ₐ[U] PadicAlgCl p, σ • y = y) ∧ (p : O) ∣ x - y ^ p := by
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  have hxc : (x : ℂ_[p]) ∈ MulAction.fixedPoints (PadicAlgCl p ≃ₐ[U] PadicAlgCl p) ℂ_[p] :=
    fun σ ↦ by rw [← galoisEquiv_apply_coe, ← smul_eq_galoisEquiv, hx]
  rw [fixedPoints_algEquiv_eq_closure, Metric.mem_closure_iff] at hxc
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hxc _ hp0
  rw [dist_eq_norm] at hu
  have hu1 : ‖(u : PadicAlgCl p)‖ ≤ 1 := by
    rw [← UniformSpace.Completion.norm_coe,
      ← sub_sub_cancel (x : ℂ_[p]) ((u : PadicAlgCl p) : ℂ_[p])]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans
      (max_le (PadicComplexInt.mem_iff_norm_le_one.mp x.property)
        (hu.le.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_le))))
  obtain ⟨y, hyU, hy1, hy⟩ := PadicAlgCl.exists_norm_sub_pow_le u.property hu1
  refine ⟨⟨(y : ℂ_[p]), PadicComplexInt.mem_iff_norm_le_one.mpr
    (by rwa [UniformSpace.Completion.norm_coe])⟩, fun σ ↦ Subtype.ext ?_, ?_⟩
  · rw [smul_eq_galoisEquiv, galoisEquiv_apply_coe]
    exact algEquiv_smul_coe_intermediateField σ ⟨y, hyU⟩
  · rw [PadicComplexInt.dvd_iff_norm_coe_le]
    have h := IsUltrametricDist.norm_add_le_max ((x : ℂ_[p]) - (u : PadicAlgCl p))
      (((u : PadicAlgCl p) : ℂ_[p]) - (y : ℂ_[p]) ^ p)
    have hcoe : ((u : PadicAlgCl p) : ℂ_[p]) - (y : ℂ_[p]) ^ p =
        (((u : PadicAlgCl p) - y ^ p : PadicAlgCl p) : ℂ_[p]) := by
      simp only [PadicComplex.coe_eq, map_sub, map_pow]
    rw [sub_add_sub_cancel, hcoe, UniformSpace.Completion.norm_coe] at h
    simpa using h.trans (max_le hu.le hy)

/-- Every element of `ℂ_p` fixed by `Gal(PadicAlgCl p / ℚ_p^{ur})` is the residue of an element of
`B_dR⁺` with the same property. -/
private theorem exists_smul_eq_and_bDeRhamPlusResidue_eq_of_maximalUnramified {y : ℂ_[p]}
    (hy : ∀ σ : PadicAlgCl p ≃ₐ[U] PadicAlgCl p, σ • y = y) :
    ∃ b : BDeRhamPlus O p, (∀ σ : PadicAlgCl p ≃ₐ[U] PadicAlgCl p, σ • b = b) ∧
      bDeRhamPlusResidue O p ℂ_[p] b = y := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖(p : ℂ_[p]) ^ n * y‖ ≤ 1 := by
    obtain ⟨n, hn⟩ :=
      pow_unbounded_of_one_lt ‖y‖ (Nat.one_lt_cast.mpr hp.out.one_lt : (1 : ℝ) < p)
    refine ⟨n, ?_⟩
    rw [norm_mul, norm_pow, PadicComplex.norm_p, inv_pow]
    exact inv_mul_le_one_of_le₀ hn.le (by positivity)
  let x : O := ⟨(p : ℂ_[p]) ^ n * y, PadicComplexInt.mem_iff_norm_le_one.mpr hn⟩
  have hx (σ : PadicAlgCl p ≃ₐ[U] PadicAlgCl p) : σ • x = x := Subtype.ext <| by
    rw [smul_eq_galoisEquiv, galoisEquiv_apply_coe, algEquiv_smul_mul, hy σ]
    congr 1
    simp [algEquiv_smul_eq_toRingHom]
  obtain ⟨w, hw, hwx⟩ := WittVector.exists_smul_eq_and_fontaineTheta_eq
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    (fun _ ↦ exists_dvd_sub_pow) hx
  refine ⟨PadicAlgCl.toBDeRhamPlus p ((p : PadicAlgCl p) ^ n)⁻¹ * toBDeRhamPlus O p w,
    fun σ ↦ ?_, ?_⟩
  · rw [smul_mul', PadicAlgCl.smul_toBDeRhamPlus, BDeRhamPlus.smul_toBDeRhamPlus, hw]
    simp
  · rw [map_mul, PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus, bDeRhamPlusResidue_toBDeRhamPlus,
      hwx]
    have h0 : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    simp [x, PadicComplex.coe_eq, h0]

variable {M : IntermediateField (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) (PadicAlgCl p)}
  [FiniteDimensional (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) M]

/-- **The completion of `M`.** For `M` finite over `ℚ_p^{ur}`, every element of `ℂ_p` fixed by `G_M`
lies in the span of `M` over the field of `Gal(PadicAlgCl p / ℚ_p^{ur})`-invariants of `ℂ_p`, the
completion of `ℚ_p^{ur}`: this span is finite-dimensional over a complete field, hence closed. -/
theorem mem_span_fixedPoints_of_forall_smul_eq {y : ℂ_[p]}
    (hy : ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • y = y) :
    y ∈ Submodule.span (FixedPoints.subfield (PadicAlgCl p ≃ₐ[U] PadicAlgCl p) ℂ_[p])
      (Set.range fun m : M ↦ ((m : PadicAlgCl p) : ℂ_[p])) := by
  set F : Subfield ℂ_[p] := FixedPoints.subfield (PadicAlgCl p ≃ₐ[U] PadicAlgCl p) ℂ_[p]
  have hF : IsClosed (F : Set ℂ_[p]) := by
    -- By definition, `F` has the carrier `MulAction.fixedPoints _ _`.
    have h : (F : Set ℂ_[p]) = MulAction.fixedPoints (PadicAlgCl p ≃ₐ[U] PadicAlgCl p) ℂ_[p] :=
      rfl
    rw [h, fixedPoints_algEquiv_eq_closure]
    exact isClosed_closure
  have : CompleteSpace F := hF.completeSpace_coe
  have hnorm : ∃ c : F, 1 < ‖c‖ := by
    refine ⟨(p : F)⁻¹, ?_⟩
    rw [norm_inv, AddSubgroupClass.coe_norm, SubringClass.coe_natCast, PadicComplex.norm_p, inv_inv]
    exact_mod_cast hp.out.one_lt
  let : NontriviallyNormedField F := { (inferInstance : NormedField F) with non_trivial := hnorm }
  let b := Module.finBasis U M
  let V : Submodule F ℂ_[p] :=
    Submodule.span F (Set.range fun i ↦ ((b i : PadicAlgCl p) : ℂ_[p]))
  have hMV : (Set.range fun m : M ↦ ((m : PadicAlgCl p) : ℂ_[p])) ⊆ V := by
    refine Set.range_subset_iff.mpr fun m ↦ ?_
    have h : ((m : PadicAlgCl p) : ℂ_[p]) =
        ∑ i, ((b.repr m i : PadicAlgCl p) : ℂ_[p]) * ((b i : PadicAlgCl p) : ℂ_[p]) := by
      have h := congrArg (fun m : M ↦ algebraMap (PadicAlgCl p) ℂ_[p] m) (b.sum_repr m)
      simpa [PadicComplex.coe_eq, Algebra.smul_def] using h.symm
    rw [h]
    exact Submodule.sum_mem _ fun i _ ↦ V.smul_mem
      (⟨_, fun σ ↦ algEquiv_smul_coe_intermediateField σ (b.repr m i)⟩ : F)
      (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional F V := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have hyc := (fixedPoints_algEquiv_completion_eq_closure (F := M) hp.out
    (PadicAlgCl.norm_p_lt_one p)).subset hy
  simp only [IntermediateField.algebraMap_apply] at hyc
  have hyV : y ∈ V := closure_minimal hMV V.isClosed_of_finiteDimensional hyc
  refine Submodule.span_mono ?_ hyV
  rintro _ ⟨i, rfl⟩
  exact ⟨b i, rfl⟩

/-- **Lifting invariants of `ℂ_p` to `B_dR⁺`.** For `M` finite over `ℚ_p^{ur}`, every element of
`ℂ_p` fixed by `G_M` is the residue of an element of `B_dR⁺` fixed by `G_M`. -/
theorem exists_smul_eq_and_bDeRhamPlusResidue_eq {y : ℂ_[p]}
    (hy : ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • y = y) :
    ∃ b : BDeRhamPlus O p, (∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • b = b) ∧
      bDeRhamPlusResidue O p ℂ_[p] b = y := by
  -- The residues of invariants form a subring. It contains `M` and the completion of `ℚ_p^{ur}`.
  let S : Subring ℂ_[p] :=
    (FixedPoints.subring (BDeRhamPlus O p) (PadicAlgCl p ≃ₐ[M] PadicAlgCl p)).map
      (bDeRhamPlusResidue O p ℂ_[p])
  suffices h : y ∈ S from h
  refine Submodule.span_induction ?_ S.zero_mem (fun _ _ _ _ ↦ S.add_mem)
    (fun c _ _ hv ↦ S.mul_mem ?_ hv) (mem_span_fixedPoints_of_forall_smul_eq hy)
  · rintro _ ⟨m, rfl⟩
    refine ⟨PadicAlgCl.toBDeRhamPlus p m, fun σ ↦ ?_,
      PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus p m⟩
    rw [PadicAlgCl.smul_toBDeRhamPlus]
    exact congrArg _ (σ.commutes m)
  · obtain ⟨b, hb, h⟩ := exists_smul_eq_and_bDeRhamPlusResidue_eq_of_maximalUnramified c.property
    exact ⟨b, fun σ ↦ by rw [← restrictScalars_smul_bDeRhamPlus (K := U), hb], h⟩

variable (M) in
/-- Restriction of scalars `G_M → Gal(PadicAlgCl p / ℚ_p)`. -/
private noncomputable abbrev restrictHom :
    (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
  AlgEquiv.restrictScalarsHom ℚ_[p]

omit [FiniteDimensional (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) M] in
private theorem restrictHom_smul (σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p) (y : ℂ_[p]) :
    restrictHom M σ • y = σ • y :=
  UniformSpace.Completion.algEquiv_restrictScalars_smul σ y

/-- Tate's vanishing theorem over `M`, stated through `restrictHom`. -/
private theorem eq_zero_of_forall_twist_mul_restrictHom_smul_eq (n : ℤ) (hn : n ≠ 0) (y : ℂ_[p])
    (hy : ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p,
      twist n (restrictHom M σ).toRingEquiv * restrictHom M σ • y = y) : y = 0 := by
  refine eq_zero_of_forall_twist_mul_smul_eq_maximalUnramifiedExtension (M := M) hn fun σ ↦ ?_
  have h : (restrictHom M σ).toRingEquiv = σ.toRingEquiv := by
    ext
    simp
  rw [← h, ← restrictHom_smul]
  exact hy σ

section Invariants

variable {B : Type*} [Field B] [Algebra (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [IsFractionRing (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [MulSemiringAction (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) B]
  [SMulDistribClass (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) (BDeRhamPlus 𝓞_ℂ_[p] p) B]

/-- **Invariants of `B_dR` modulo `B_dR⁺`-submodules.** Let `M` be finite over `ℚ_p^{ur}` and `B`
the fraction field of `B_dR⁺`. Modulo every `B_dR⁺`-submodule of `B`, each `G_M`-invariant class of
`B` is represented by a `G_M`-invariant element of `B_dR⁺`. -/
theorem exists_sub_algebraMap_mem_of_forall_smul_sub_mem (S : Submodule (BDeRhamPlus O p) B) {x : B}
    (hx : ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • x - x ∈ S) :
    ∃ b : BDeRhamPlus O p, (∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • b = b) ∧
      x - algebraMap (BDeRhamPlus O p) B b ∈ S := by
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
  exact PadicComplex.exists_mem_sub_algebraMap_mem_of_smul_sub_mem
    (F := {b | ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • b = b})
    (restrictHom M) eq_zero_of_forall_twist_mul_restrictHom_smul_eq
    (fun σ r ↦ (algebraMap.smul' σ r B).symm) (bDeRhamPlusResidue O p ℂ_[p])
    (fun σ b ↦ (bDeRhamPlusResidue_smul σ b).trans (restrictHom_smul σ _).symm)
    (PadicAlgCl.toBDeRhamPlus p) (PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus p)
    (irreducible_bDeRhamLogarithm hε) (smul_bDeRhamLogarithm hε.untilt_eq_one)
    (fun _ hb ↦ hb)
    (fun y hy ↦ exists_smul_eq_and_bDeRhamPlusResidue_eq fun σ ↦
      (restrictHom_smul σ y).symm.trans (hy σ)) S hx

end Invariants

variable (M) in
/-- **The invariants of `B_dR⁺`.** For `M` finite over `ℚ_p^{ur}`, the residue map `B_dR⁺ → ℂ_p`
restricts to an isomorphism from the ring of `G_M`-invariants of `B_dR⁺` to the field of
`G_M`-invariants of `ℂ_p`, which is the closure of `M` in `ℂ_p`. -/
noncomputable def fixedPointsBDeRhamPlusEquiv :
    FixedPoints.subring (BDeRhamPlus 𝓞_ℂ_[p] p) (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ≃+*
      FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p] :=
  RingEquiv.ofBijective
    (((bDeRhamPlusResidue O p ℂ_[p]).comp (FixedPoints.subring _ _).subtype).codRestrict
      (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) fun b σ ↦
        (bDeRhamPlusResidue_smul σ (b : BDeRhamPlus O p)).symm.trans (congrArg _ (b.property σ)))
    ⟨(injective_iff_map_eq_zero _).mpr fun b hb ↦ by
      obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
      let := IsFractionRing.mulSemiringAction (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) (BDeRhamPlus O p)
        (FractionRing (BDeRhamPlus O p))
      exact Subtype.ext <| PadicComplex.eq_zero_of_forall_smul_eq_of_map_eq_zero
        (K := FractionRing (BDeRhamPlus O p)) (restrictHom M)
        eq_zero_of_forall_twist_mul_restrictHom_smul_eq
        (fun σ r ↦ (algebraMap.smul' σ r _).symm) (bDeRhamPlusResidue O p ℂ_[p])
        (fun σ b ↦ (bDeRhamPlusResidue_smul σ b).trans (restrictHom_smul σ _).symm)
        (PadicAlgCl.toBDeRhamPlus p) (PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus p)
        (irreducible_bDeRhamLogarithm hε) (smul_bDeRhamLogarithm hε.untilt_eq_one)
        b.property (congrArg Subtype.val hb),
    fun y ↦ by
      obtain ⟨b, hb, hby⟩ := exists_smul_eq_and_bDeRhamPlusResidue_eq y.property
      exact ⟨⟨b, hb⟩, Subtype.ext hby⟩⟩

/-- `fixedPointsBDeRhamPlusEquiv` is given by the residue map `B_dR⁺ → ℂ_p`. -/
@[simp]
theorem coe_fixedPointsBDeRhamPlusEquiv_apply
    (b : FixedPoints.subring (BDeRhamPlus 𝓞_ℂ_[p] p) (PadicAlgCl p ≃ₐ[M] PadicAlgCl p)) :
    (fixedPointsBDeRhamPlusEquiv M b : ℂ_[p]) = bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p] b :=
  (rfl)

section Lattice

variable {L B D : Type*} [Field L] [Algebra L (BDeRhamPlus 𝓞_ℂ_[p] p)]
  [Field B] [Algebra L B] [Algebra (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [IsScalarTower L (BDeRhamPlus 𝓞_ℂ_[p] p) B] [IsFractionRing (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [MulSemiringAction (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) B]
  [SMulDistribClass (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  (hL : ∀ b : BDeRhamPlus 𝓞_ℂ_[p] p, (∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • b = b) →
    b ∈ Set.range (algebraMap L (BDeRhamPlus 𝓞_ℂ_[p] p)))

include hL in
/-- If the image of a field `L` in `B_dR⁺` contains the `G_M`-invariants, then modulo every
`B_dR⁺`-submodule of `B_dR` each `G_M`-invariant class comes from `L`. -/
theorem exists_sub_algebraMap_mem_of_fixedPoints_subset_range (S : Submodule (BDeRhamPlus O p) B)
    (x : B) (hx : ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • x - x ∈ S) :
    ∃ a : L, x - algebraMap L B a ∈ S := by
  obtain ⟨b, hb, h⟩ := exists_sub_algebraMap_mem_of_forall_smul_sub_mem S hx
  obtain ⟨a, rfl⟩ := hL b hb
  exact ⟨a, by rwa [IsScalarTower.algebraMap_apply L (BDeRhamPlus O p) B]⟩

variable [SMulCommClass L (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) B] [AddCommGroup D] [Module L D]
  [FiniteDimensional L D] {ϖ : BDeRhamPlus 𝓞_ℂ_[p] p} (hϖ : Irreducible ϖ)

open TensorProduct in
/-- **Galois-stable `B_dR⁺`-lattices and filtrations.** Let `M` be finite over `ℚ_p^{ur}`, and let
`L` be the field of `G_M`-invariants of `B_dR⁺`, which is the completion of `M`
(`fixedPointsBDeRhamPlusEquiv`). For a finite-dimensional `L`-vector space `D` and a uniformizer `t`
of `B_dR⁺`, sending `Λ` to `Fⁱ = {d | t⁻ⁱ ⊗ d ∈ Λ}` is a bijection from the `G_M`-stable
`B_dR⁺`-lattices in `B_dR ⊗[L] D` with elementary divisors `-wⱼ` relative to `B_dR⁺ ⊗[L] D` to the
filtrations of `D` of type `w`. This is `TauCeti.stableLatticeOfTypeEquiv` for `B_dR⁺`. -/
noncomputable def bDeRhamLatticeOfTypeEquiv {ι : Type*} [Fintype ι] (w : ι → ℤ) :
    {Λ : Submodule (BDeRhamPlus 𝓞_ℂ_[p] p) (B ⊗[L] D) //
      (∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, ∀ v ∈ Λ, σ • v ∈ Λ) ∧ ∃ _ : Λ.IsFullLattice B,
        (standardLattice L (BDeRhamPlus 𝓞_ℂ_[p] p) B D).latticeElementaryDivisors B Λ =
          Finset.univ.val.map fun j ↦ -w j} ≃
      {F : ℤ → Submodule L D // HasFiltrationType F w} :=
  stableLatticeOfTypeEquiv (exists_sub_algebraMap_mem_of_fixedPoints_subset_range hL) hϖ w

/-- `bDeRhamLatticeOfTypeEquiv` sends `Λ` to the filtration `Fⁱ = {d | t⁻ⁱ ⊗ d ∈ Λ}`. -/
@[simp]
theorem coe_bDeRhamLatticeOfTypeEquiv_apply {ι : Type*} [Fintype ι] (w : ι → ℤ) (Λ) :
    (bDeRhamLatticeOfTypeEquiv (B := B) (D := D) hL hϖ w Λ : ℤ → Submodule L D) =
      rationalFiltration ϖ Λ.val :=
  coe_stableLatticeOfTypeEquiv_apply _ hϖ w Λ

/-- The inverse of `bDeRhamLatticeOfTypeEquiv` sends `F` to `∑ᵢ t⁻ⁱ B_dR⁺ ⊗ Fⁱ`. -/
@[simp]
theorem coe_bDeRhamLatticeOfTypeEquiv_symm_apply {ι : Type*} [Fintype ι] (w : ι → ℤ) (F) :
    ((bDeRhamLatticeOfTypeEquiv (B := B) (D := D) hL hϖ w).symm F).val =
      filtrationLattice B ϖ F.val :=
  coe_stableLatticeOfTypeEquiv_symm_apply _ hϖ w F

end Lattice

end TauCeti.PadicComplexInt
