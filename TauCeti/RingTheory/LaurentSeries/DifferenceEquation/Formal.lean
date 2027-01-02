/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.WeightedLattice
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.Quotient.Lift
import TauCeti.Topology.Algebra.IsUniformGroup.Submodule
import TauCeti.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
import TauCeti.Topology.Algebra.Nonarchimedean.Pi
import TauCeti.Topology.Algebra.Valued.Nonarchimedean

/-!
# Formal difference equations on Laurent series and invariant lattices

On a finite tuple of Laurent series over a field, an additive operator raising the lower bound on
exponents has iterates tending to zero. The nonarchimedean Neumann series
(`NonarchimedeanAddGroup.tsum_iterate_sub_apply_tsum_iterate`) then solves the inhomogeneous
difference equation, with uniqueness from the Hausdorff topology.
It suffices for one positive iterate to raise the bound, by the finite geometric-sum identity.

The inverse preserves every closed invariant additive subgroup.
For the opposite slope one applies the same argument to the inverse shift. A diagonal iterate
at slope zero leads instead to separate coefficient equations. The coefficient criterion
works for any index type and any additive commutative group of coefficients. Its rescaling
specialization also allows arbitrary index types and any commutative coefficient ring.
The weighted lattice at level `a` with weights `w` starts in degree `⌈a - w i⌉` on component
`i`. Taking integer weights `w i = -b i` and level zero recovers arbitrary cutoffs `b i`.
Restricting to a lattice avoids imposing invertibility at excluded degrees, for instance
at degree zero when correcting a frame without changing its constant term.
For the rescaled matrix operator, `Matrix.bijOn_mulVec_rescale_sub` gives the restricted
inverse on every closed invariant additive subgroup and recovers the whole-field inverse.
For a diagonal iterate, projection to principal parts identifies the fibers of the full
difference operator with the fibers on the quotient by any such nonresonant tail. This
retains the resonant terms, including the constant terms for a trivial character.

In particular, for a matrix `B` with entries of positive order and the dilation `σ`, the equation
`σ(x) - Bx = y` has a unique formal Laurent solution. This is the formal calculation used for
nonzero slopes in Ramis, Sauloy and Zhang, *Local analytic classification of q-difference
equations*, §3.1.1 and Appendix A.7.
-/

public section

open Filter Module Topology
open scoped LaurentSeries Kronecker

namespace TauCeti.LaurentSeries

variable {K ι : Type*} [Field K] [Finite ι]

private theorem tendsto_pow_zero_of_mem_lattice_succ {S : Submodule ℤ (ι → K⸨X⸩)}
    (T : Module.End ℤ S) (hT : ∀ (a : ℤ) (x : S), (∀ i, x.val i ∈ lattice K K a) →
      ∀ i, (T x).val i ∈ lattice K K (a + 1)) (x : S) :
    Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_forall_mem_lattice K x.val
  let F (n : ℕ) : Submodule ℤ S := (weightedLattice ℤ K (0 : ι → ℤ) (b + n)).submoduleOf S
  have hmem (n : ℕ) (y : S) : y ∈ F n ↔ ∀ i, y.val i ∈ lattice K K (b + n) := by
    simp only [F, Submodule.mem_submoduleOf, mem_weightedLattice_iff, Int.cast_id, Pi.zero_apply,
      add_zero, mem_lattice_iff]
  have hF (n : ℕ) : (F n).map T ≤ F (n + 1) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hmem]
    simpa only [Nat.cast_succ, ← add_assoc] using hT _ y ((hmem n y).mp hy)
  have hg (n : ℕ) : ∀ i, ((T ^ n) x).val i ∈ lattice K K (b + n) := by
    have hx0 : x ∈ F 0 := (hmem 0 x).mpr (by simpa using hb)
    have hpow := Module.End.pow_apply_mem_of_map_le hF hx0 n
    rw [zero_add] at hpow
    exact (hmem n _).mp hpow
  rw [tendsto_subtype_rng, Submodule.coe_zero]
  refine tendsto_zero_iff_eventually_mem_lattice.mpr fun a ↦ ?_
  filter_upwards [eventually_ge_atTop (a - b).toNat] with n hn i
  exact lattice_antitone (by omega : a ≤ b + (n : ℤ)) (hg n i)

/-- If some power of `T` raises every uniform lower bound by one on a closed invariant
additive subgroup, then `T - 1` is bijective on that subgroup. -/
theorem _root_.Module.End.bijOn_sub_one_of_pow_mem_lattice_succ
    (T : Module.End ℤ (ι → K⸨X⸩))
    {S : Submodule ℤ (ι → K⸨X⸩)} (hS : ∀ x ∈ S, T x ∈ S)
    (hc : IsClosed (S : Set (ι → K⸨X⸩)))
    (r : ℕ) (hT : ∀ (a : ℤ) (x : ι → K⸨X⸩), x ∈ S → (∀ i, x i ∈ lattice K K a) →
      ∀ i, (T ^ r) x i ∈ lattice K K (a + 1)) :
    Set.BijOn ⇑(T - 1) (S : Set (ι → K⸨X⸩)) S := by
  apply T.bijOn_sub_one_of_pow_sub_one hS (r := r)
  have hr := Module.End.pow_apply_mem_of_forall_mem r hS
  let U : Module.End ℤ S := (T ^ r).restrict hr
  have hU (a : ℤ) (x : S) (hx : ∀ i, x.val i ∈ lattice K K a) :
      ∀ i, (U x).val i ∈ lattice K K (a + 1) := by
    simpa only [U, LinearMap.coe_restrict_apply] using hT a x x.property hx
  have hcont : Continuous U := by
    apply continuous_of_continuousAt_zero U
    rw [ContinuousAt, map_zero, tendsto_subtype_rng, Submodule.coe_zero,
      tendsto_zero_iff_eventually_mem_lattice]
    intro a
    have hval : Tendsto (fun x : S ↦ x.val) (𝓝 0) (𝓝 0) :=
      tendsto_subtype_rng.mp tendsto_id
    filter_upwards [(tendsto_zero_iff_eventually_mem_lattice.mp hval) (a - 1)] with x hx
    simpa only [sub_add_cancel] using hU (a - 1) x hx
  have : CompleteSpace S := hc.completeSpace_coe
  have : NonarchimedeanAddGroup S := inferInstanceAs (NonarchimedeanAddGroup S.toAddSubgroup)
  have hb := U.toAddMonoidHom.sub_id_bijective_of_tendsto_iterate_zero hcont fun x ↦ by
    simpa only [LinearMap.toAddMonoidHom_coe, pow_apply_eq_iterate] using
      tendsto_pow_zero_of_mem_lattice_succ U hU x
  have hmr : ∀ x ∈ S, (T ^ r - 1) x ∈ S := fun x hx ↦ S.sub_mem (hr x hx) hx
  apply (LinearMap.bijective_restrict_iff (f := T ^ r - 1) (p := S) (q := S) hmr).mp
  have he : ⇑(U.toAddMonoidHom - AddMonoidHom.id S) = ⇑((T ^ r - 1).restrict hmr) := by
    funext x
    apply Subtype.ext
    simp only [sub_apply, Submodule.coe_sub, LinearMap.toAddMonoidHom_coe, AddMonoidHom.id_apply,
      U, LinearMap.coe_restrict_apply, LinearMap.sub_apply, one_apply_eq_self]
  rwa [he] at hb

/-- If a positive iterate of a Laurent-series operator raises every lower bound on exponents,
subtracting the identity from the operator gives a bijection. -/
theorem _root_.Module.End.sub_one_bijective_of_pow_mem_lattice_succ
    (T : Module.End ℤ (ι → K⸨X⸩)) (r : ℕ)
    (hT : ∀ (a : ℤ) (x : ι → K⸨X⸩), (∀ i, x i ∈ lattice K K a) →
      ∀ i, (T ^ r) x i ∈ lattice K K (a + 1)) :
    Function.Bijective ⇑(T - 1) := by
  apply Set.bijOn_univ.mp
  exact T.bijOn_sub_one_of_pow_mem_lattice_succ (S := ⊤) (fun _ _ ↦ Submodule.mem_top)
    isClosed_univ r (fun a x _ ↦ hT a x)

/-- If an iterate of an additive endomorphism raises Laurent order in a finite basis,
subtracting the identity from the endomorphism gives a bijection. -/
theorem _root_.AddMonoidHom.sub_id_bijective_of_iterate_mem_lattice_succ
    {V : Type*} [AddCommGroup V] [Module K⸨X⸩ V]
    (F : V →+ V) (b : Basis ι K⸨X⸩ V) (r : ℕ)
    (h : ∀ (a : ℤ) (x : V), (∀ i, b.equivFun x i ∈ lattice K K a) →
      ∀ i, b.equivFun (F^[r] x) i ∈ lattice K K (a + 1)) :
    Function.Bijective ⇑(F - AddMonoidHom.id V) := by
  let e : V ≃ₗ[ℤ] (ι → K⸨X⸩) := b.equivFun.restrictScalars ℤ
  let U : Module.End ℤ V := F.toIntLinearMap
  let T := e.conjRingEquiv U
  have hU : ⇑U = ⇑F := AddMonoidHom.coe_toIntLinearMap F
  have he (x : V) : e x = b.equivFun x := LinearEquiv.restrictScalars_apply ℤ _ x
  have hT (a : ℤ) (x : ι → K⸨X⸩) (hx : ∀ i, x i ∈ lattice K K a) (i : ι) :
      (T ^ r) x i ∈ lattice K K (a + 1) := by
    have hx' : ∀ j, b.equivFun (e.symm x) j ∈ lattice K K a := by
      rw [← he, e.apply_symm_apply]
      exact hx
    rw [← (e.conjRingEquiv).map_pow]
    simpa only [LinearEquiv.conjRingEquiv_apply_apply, pow_apply_eq_iterate, hU, he] using
      h a (e.symm x) hx' i
  have hunit := (Module.End.isUnit_iff (T - 1)).mpr
    (T.sub_one_bijective_of_pow_mem_lattice_succ r hT)
  have hunit' : IsUnit (U - 1) := by
    simpa only [T, map_sub, map_one, RingEquiv.symm_apply_apply] using
      hunit.map e.conjRingEquiv.symm
  have hdiff : ⇑(U - 1) = ⇑(F - AddMonoidHom.id V) := by
    funext x
    simp only [LinearMap.sub_apply, one_apply_eq_self, hU, sub_apply,
      AddMonoidHom.id_apply]
  rw [← hdiff]
  exact (Module.End.isUnit_iff _).mp hunit'

/-- For an expanding shift the difference maps a closed subgroup onto its image under
the shift if the inverse preserves the subgroup and some inverse power raises every uniform
lower bound by one on the subgroup. -/
theorem _root_.LinearEquiv.bijOn_one_sub_of_symm_pow_mem_lattice_succ
    (T : (ι → K⸨X⸩) ≃ₗ[ℤ] (ι → K⸨X⸩))
    {S : Submodule ℤ (ι → K⸨X⸩)} (hS : ∀ x ∈ S, T.symm x ∈ S)
    (hc : IsClosed (S : Set (ι → K⸨X⸩)))
    (r : ℕ) (hT : ∀ (a : ℤ) (x : ι → K⸨X⸩), x ∈ S → (∀ i, x i ∈ lattice K K a) →
      ∀ i, (T.symm.toLinearMap ^ r) x i ∈ lattice K K (a + 1)) :
    Set.BijOn (fun x ↦ x - T x) S (T '' S) := by
  have h := Module.End.bijOn_sub_one_of_pow_mem_lattice_succ T.symm.toLinearMap hS hc r hT
  refine (T.injective.injOn.bijOn_image.comp h).congr ?_
  intro x _
  simp

open HahnSeries
section Weighted

variable {ι Γ A : Type*} [Ring Γ] [LinearOrder Γ] [FloorRing Γ] [Ring A]
  (w : ι → Γ) (a : Γ)

/-- Suppose `T` preserves the weighted lattice and a power acts separately on each coefficient.
Then the difference is bijective on it if each allowed coefficient difference is bijective. -/
theorem _root_.Module.End.bijOn_sub_one_of_pow_coeff {V : Type*} [AddCommGroup V] [Module A V]
    (T : Module.End A (ι → HahnSeries ℤ V))
    (hT : ∀ x ∈ weightedLattice A V w a, T x ∈ weightedLattice A V w a)
    (r : ℕ) (f : ι → ℤ → V → V)
    (hf : ∀ i k, ⌈a - w i⌉ ≤ k → Function.Bijective (fun z ↦ f i k z - z))
    (hr : ∀ x ∈ weightedLattice A V w a, ∀ i k, ⌈a - w i⌉ ≤ k →
      ((T ^ r) x i).coeff k = f i k ((x i).coeff k)) :
    Set.BijOn ⇑(T - 1) (weightedLattice A V w a) (weightedLattice A V w a) := by
  apply T.bijOn_sub_one_of_pow_sub_one hT (r := r)
  have hm : Set.MapsTo ⇑(T ^ r - 1) (weightedLattice A V w a) (weightedLattice A V w a) :=
    fun x hx ↦ (weightedLattice A V w a).sub_mem
      (Module.End.pow_apply_mem_of_forall_mem r hT x hx) hx
  have hc (x : ι → HahnSeries ℤ V) (hx : x ∈ weightedLattice A V w a)
      (i : ι) (k : ℤ) (hk : ⌈a - w i⌉ ≤ k) :
      ((T ^ r - 1) x i).coeff k = f i k ((x i).coeff k) - (x i).coeff k := by
    rw [LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, coeff_sub, hr x hx i k hk]
  have mem (x : ι → HahnSeries ℤ V) := (mem_weightedLattice_iff_forall_mem_lattice A w a x).mp
  refine ⟨hm, ?_, ?_⟩
  · intro x hx y hy he
    funext i
    refine eq_of_mem_lattice_of_coeff_eq (mem x hx i) (mem y hy i) ?_
    intro k hk
    exact (hf i k hk).1 (by dsimp only; rw [← hc x hx i k hk, he, hc y hy i k hk])
  · intro y hy
    choose z hz using fun i k (hk : ⌈a - w i⌉ ≤ k) ↦ (hf i k hk).2 ((y i).coeff k)
    let c (i : ι) (k : ℤ) := if hk : ⌈a - w i⌉ ≤ k then z i k hk else 0
    have hb (i : ι) : BddBelow (Function.support (c i)) := by
      refine ⟨⌈a - w i⌉, fun k hk ↦ ?_⟩
      by_contra hn
      exact hk (by simp [c, hn])
    let x (i : ι) := HahnSeries.ofSuppBddBelow (c i) (hb i)
    have hx : x ∈ weightedLattice A V w a := by
      refine (mem_weightedLattice_iff_forall_mem_lattice ..).mpr fun i ↦ ?_
      exact mem_lattice_iff.mpr fun k hk ↦ by
        simp only [x, coeff_ofSuppBddBelow, c, not_le.mpr hk, dite_false]
    refine ⟨x, hx, ?_⟩
    funext i
    refine eq_of_mem_lattice_of_coeff_eq (mem _ (hm hx) i) (mem y hy i) ?_
    intro k hk
    rw [hc _ hx i k hk]
    simp only [x, coeff_ofSuppBddBelow, c, hk, dite_true]
    exact hz i k hk

variable {R : Type*} [CommRing R] [Module A R]

/-- If `T` preserves the weighted lattice and `T ^ r` acts on component `i` by
`c i • rescale (q i)`, then `T - 1` is bijective on this lattice provided each
`c i * q i ^ k - 1` with `k ≥ ⌈a - w i⌉` is a unit. -/
theorem _root_.Module.End.bijOn_sub_one_of_pow_rescale
    (T : Module.End A (ι → R⸨X⸩))
    (hT : ∀ x ∈ weightedLattice A R w a, T x ∈ weightedLattice A R w a)
    (r : ℕ) (q : ι → Rˣ) (c : ι → R)
    (hr : ∀ x ∈ weightedLattice A R w a, ∀ i, (T ^ r) x i = c i • rescale (q i) (x i))
    (hc : ∀ i, ∀ k ≥ ⌈a - w i⌉, IsUnit (c i * ↑(q i ^ k) - 1)) :
    Set.BijOn ⇑(T - 1) (weightedLattice A R w a) (weightedLattice A R w a) := by
  refine T.bijOn_sub_one_of_pow_coeff w a hT r (fun i k z ↦ c i * ↑(q i ^ k) * z) ?_ ?_
  · intro i k hk
    simpa only [sub_mul, one_mul] using IsUnit.isUnit_iff_mulLeft_bijective.mp (hc i k hk)
  · intro x hx i k _
    rw [hr x hx, coeff_smul, coeff_rescale, smul_eq_mul, mul_assoc]

/-- Reduction to principal parts for a difference operator with a diagonal iterate.
On a stable weighted lattice with unit coefficient differences, projection identifies
solution fibers with those on the quotient, which can retain resonant degrees. -/
theorem _root_.Module.End.bijOn_mkQ_sub_one_of_pow_rescale
    (T : Module.End A (ι → R⸨X⸩))
    (hT : ∀ x ∈ weightedLattice A R w a, T x ∈ weightedLattice A R w a)
    (r : ℕ) (q : ι → Rˣ) (c : ι → R)
    (hr : ∀ x ∈ weightedLattice A R w a, ∀ i, (T ^ r) x i = c i • rescale (q i) (x i))
    (hc : ∀ i, ∀ k ≥ ⌈a - w i⌉, IsUnit (c i * ↑(q i ^ k) - 1)) (y : ι → R⸨X⸩) :
    Set.BijOn (weightedLattice A R w a).mkQ {x | (T - 1) x = y}
      {x | ((weightedLattice A R w a).mapQ (weightedLattice A R w a) T
        (fun {_} hx ↦ hT _ hx) - 1) x = (weightedLattice A R w a).mkQ y} :=
  T.bijOn_mkQ_sub_one (fun {_} hx ↦ hT _ hx) (T.bijOn_sub_one_of_pow_rescale w a hT r q c hr hc) y

end Weighted

end TauCeti.LaurentSeries

namespace Matrix

open TauCeti.LaurentSeries

variable {K ι : Type*} [Field K]

variable [Fintype ι]

/-- The formal difference operator for a positive-order matrix restricts to a bijection
on each closed additive subgroup stable under the rescaled matrix action. In particular,
a right hand side in such a lattice has a unique solution in the same lattice. -/
theorem bijOn_mulVec_rescale_sub (B : Matrix ι ι K⸨X⸩) (q : Kˣ)
    (hB : ∀ i j, B i j ∈ lattice K K 1) {S : Submodule ℤ (ι → K⸨X⸩)}
    (hS : ∀ x ∈ S, B *ᵥ (fun j ↦ rescale q (x j)) ∈ S)
    (hc : IsClosed (S : Set (ι → K⸨X⸩))) :
    Set.BijOn (fun x : ι → K⸨X⸩ ↦ B *ᵥ (fun j ↦ rescale q (x j)) - x) S S := by
  let σ : (ι → K⸨X⸩) ≃+ (ι → K⸨X⸩) :=
    AddEquiv.piCongrRight fun _ ↦ ((rescale q : K⸨X⸩ ≃+* K⸨X⸩) : K⸨X⸩ ≃+ K⸨X⸩)
  let T : Module.End ℤ (ι → K⸨X⸩) :=
    (B.mulVecLin.toAddMonoidHom.comp σ.toAddMonoidHom).toIntLinearMap
  have hσ (x : ι → K⸨X⸩) : σ x = fun j ↦ rescale q (x j) := by
    funext j
    simp only [σ, AddEquiv.piCongrRight_apply, RingEquiv.coe_toAddEquiv, AlgEquiv.coe_toRingEquiv]
  have hTx (x : ι → K⸨X⸩) : T x = B *ᵥ (fun j ↦ rescale q (x j)) := by
    simp only [T, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, AddEquiv.coe_toAddMonoidHom, Matrix.mulVecLin_apply, hσ]
  have hT (a : ℤ) (x : ι → K⸨X⸩) (hx : ∀ i, x i ∈ lattice K K a) (i : ι) :
      T x i ∈ lattice K K (a + 1) := by
    rw [hTx, Matrix.mulVec, dotProduct, add_comm a 1]
    refine Submodule.sum_mem _ fun j _ ↦ mul_mem_lattice (hB i j) ?_
    simpa only [mem_lattice_iff_le_orderTop, orderTop_rescale] using hx j
  have hdiff : ⇑(T - 1) = fun x ↦ B *ᵥ (fun j ↦ rescale q (x j)) - x := by
    funext x
    rw [LinearMap.sub_apply, one_apply_eq_self, hTx]
  rw [← hdiff]
  exact T.bijOn_sub_one_of_pow_mem_lattice_succ
    (fun x hx ↦ by rw [hTx]; exact hS x hx) hc 1 (by rw [pow_one]; exact fun a x _ ↦ hT a x)

/-- A matrix with entries in `X K[[X]]`, followed in its argument by dilation, is a contracting
Laurent-series operator. Subtracting the identity gives a bijection. -/
theorem mulVec_rescale_sub_bijective (B : Matrix ι ι K⸨X⸩) (q : Kˣ)
    (hB : ∀ i j, B i j ∈ lattice K K 1) :
    Function.Bijective (fun x : ι → K⸨X⸩ ↦ B *ᵥ (fun j ↦ rescale q (x j)) - x) := by
  apply Set.bijOn_univ.mp
  exact B.bijOn_mulVec_rescale_sub q hB (S := ⊤) (fun _ _ ↦ Submodule.mem_top)
    isClosed_univ

/-- If the entries of `B` have positive order, the inhomogeneous equation
`σ(x) - Bx = y` has a unique Laurent-series solution for every right-hand side. -/
theorem rescale_sub_mulVec_bijective (B : Matrix ι ι K⸨X⸩) (q : Kˣ)
    (hB : ∀ i j, B i j ∈ lattice K K 1) :
    Function.Bijective (fun x : ι → K⸨X⸩ ↦ (fun j ↦ rescale q (x j)) - B *ᵥ x) := by
  have hσ : Function.Bijective (Pi.map fun _ : ι ↦ rescale q) :=
    Function.Bijective.piMap fun _ ↦ (rescale q).bijective
  have hmap (x : ι → K⸨X⸩) :
      Pi.map (fun _ : ι ↦ rescale q) x = fun j ↦ rescale q (x j) :=
    funext (Pi.map_apply _ x)
  have h := (B.mulVec_rescale_sub_bijective q⁻¹ hB).comp hσ
  have hneg : Function.Bijective (fun x : ι → K⸨X⸩ ↦ -x) := neg_involutive.bijective
  have hinv (x : ι → K⸨X⸩) (j : ι) : rescale q⁻¹ (rescale q (x j)) = x j := by
    rw [map_inv, AlgEquiv.coe_inv, AlgEquiv.symm_apply_apply]
  simpa only [Function.comp_def, hmap, neg_sub, hinv] using hneg.comp h

/-- The normalized formal block equation `σ(X) - A X B = Y` has a unique solution if
`A` has entries of positive order and `B` has entries of nonnegative order. -/
theorem rescale_map_sub_mul_mul_bijective {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K⸨X⸩) (B : Matrix κ κ K⸨X⸩) (q : Kˣ)
    (hA : ∀ i j, A i j ∈ lattice K K 1) (hB : ∀ i j, B i j ∈ lattice K K 0) :
    Function.Bijective (fun X : Matrix ι κ K⸨X⸩ ↦ X.map (rescale q) - A * X * B) := by
  have hK : ∀ i j, (Bᵀ ⊗ₖ A) i j ∈ lattice K K 1 := by
    rintro ⟨i, k⟩ ⟨j, l⟩
    rw [kronecker_apply, transpose_apply]
    exact mul_mem_lattice (hB j i) (hA k l)
  have he (X : Matrix ι κ K⸨X⸩) :
      (X.map (rescale q) - A * X * B).vec =
        (fun j ↦ rescale q (X.vec j)) - (Bᵀ ⊗ₖ A) *ᵥ X.vec := by
    simp only [vec_sub, kronecker_mulVec_vec, transpose_transpose, vec_map, Function.comp_def]
  have h := ((Bᵀ ⊗ₖ A).rescale_sub_mulVec_bijective q hK).comp
    (Matrix.vec_bijective (m := ι) (n := κ) (R := K⸨X⸩))
  apply (Matrix.vec_bijective.of_comp_iff' _).mp
  simpa only [Function.comp_def, ← he] using h

end Matrix
