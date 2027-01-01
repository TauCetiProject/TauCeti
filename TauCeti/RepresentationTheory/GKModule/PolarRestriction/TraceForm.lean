/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.RepresentationTheory.GKModule.PolarRestriction
import TauCeti.LinearAlgebra.Matrix.Charpoly.IsIntegral
import TauCeti.LinearAlgebra.Matrix.Trace.IsIntegral
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import TauCeti.RingTheory.Derivation.Determinant
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Polar restrictions from a trace form

Let `φ` be a representation of a Lie algebra `𝔤` by matrices whose trace form
`B(x, y) = tr (φ x * φ y)` is nondegenerate, and let `K` act on `𝔤` compatibly with conjugation of
matrices. Let `r` be the orthogonal projection of `𝔤` onto an abelian subspace `𝔞`, and `π` an
endomorphism of `𝔤` such that every element orthogonal to the kernel of `π` has a `K`-translate in
`𝔞`. This file proves that `r`, `π` is a polar restriction
(`TauCeti.GKModule.IsPolarRestriction`).

## The argument

The form `B` identifies `S(𝔤)` with the polynomial functions on `𝔤`, so there is a matrix over
`S(𝔤)` which takes the value `φ y` at `y`. The coefficients of its characteristic polynomial are
invariant, hence its restriction `A` to `𝔞` is a matrix over `S(𝔞)` which is integral over the image
of the invariants. For `x ∈ 𝔞` the constant matrix `φ x` commutes with `A`, because `𝔞` is abelian,
so `A * φ x` is integral as well. Its trace is the function `B(x, ·)` on `𝔞`, that is, the generator
`x` of `S(𝔞)`.

The second property of a polar restriction holds because a polynomial function vanishing on all
`K`-translates of `𝔞` vanishes on the orthogonal complement of the kernel of `π`.

## Main statements

* `TauCeti.GKModule.isPolarRestriction_of_trace`: the criterion.
-/

public section

open Matrix Representation TauCeti.SymmetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.GKModule

variable {k 𝔤 K n : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} {B : LinearMap.BilinForm k 𝔤}

/-- Matrices over a symmetric algebra are equal if their values at all linear forms are. -/
private theorem matrix_ext_of_lift [Infinite k] {M : Type*} [AddCommGroup M] [Module k M]
    {P Q : Matrix n n (SymmetricAlgebra k M)}
    (h : ∀ f : Module.Dual k M,
      P.map (SymmetricAlgebra.lift f) = Q.map (SymmetricAlgebra.lift f)) : P = Q :=
  Matrix.ext fun i j ↦ eq_of_forall_lift_apply_eq fun f ↦ congr_fun₂ (h f) i j

/-- Evaluating a constant matrix over a symmetric algebra gives the matrix. -/
private theorem map_algebraMap_map_lift {M : Type*} [AddCommGroup M] [Module k M]
    (f : Module.Dual k M) (P : Matrix n n k) :
    (P.map (algebraMap k (SymmetricAlgebra k M))).map (SymmetricAlgebra.lift f) = P := by
  ext i j
  simp

variable [Fintype n] [DecidableEq n] {φ : 𝔤 →ₗ⁅k⁆ Matrix n n k} [FiniteDimensional k 𝔤]

/-- The matrix with entries in `𝔤` which represent the entries of `φ` for a nondegenerate form
`B`. -/
private noncomputable def entryMatrix (φ : 𝔤 →ₗ⁅k⁆ Matrix n n k) (hB : B.Nondegenerate) :
    Matrix n n 𝔤 :=
  .of fun i j ↦ (B.toDual hB).symm (Matrix.entryLinearMap k k i j ∘ₗ φ.toLinearMap)

private theorem apply_entryMatrix (hB : B.Nondegenerate) (i j : n) (x : 𝔤) :
    B (entryMatrix φ hB i j) x = φ x i j := by
  simp [entryMatrix, LinearMap.BilinForm.apply_toDual_symm_apply]

/-- The matrix over `S(𝔤)` whose value at the linear form `B y` is the matrix `φ y`. -/
private noncomputable def genericMatrix (φ : 𝔤 →ₗ⁅k⁆ Matrix n n k) (hB : B.Nondegenerate) :
    Matrix n n (SymmetricAlgebra k 𝔤) :=
  (entryMatrix φ hB).map (SymmetricAlgebra.ι k 𝔤)

private theorem genericMatrix_map_lift (hB : B.Nondegenerate) (hBs : ∀ x y, B x y = B y x)
    {f : Module.Dual k 𝔤} {y : 𝔤} (hf : ∀ x, f x = B y x) :
    (genericMatrix φ hB).map (SymmetricAlgebra.lift f) = φ y := by
  ext i j
  simp [genericMatrix, hf, hBs y, apply_entryMatrix]

private theorem genericMatrix_map_map_lift (hB : B.Nondegenerate) (hBs : ∀ x y, B x y = B y x)
    {M : Type*} [AddCommGroup M] [Module k M] {g : 𝔤 →ₗ[k] M} {f : Module.Dual k M} {y : 𝔤}
    (hf : ∀ x, f (g x) = B y x) :
    ((genericMatrix φ hB).map (SymmetricAlgebra.map k g)).map (SymmetricAlgebra.lift f) = φ y := by
  rw [← genericMatrix_map_lift (f := f ∘ₗ g) hB hBs hf]
  ext i j
  exact SymmetricAlgebra.lift_map_apply ..

/-- The coefficients of the characteristic polynomial of the generic matrix are invariant under `K`,
which acts on the matrix by conjugation with constant matrices. -/
private theorem charpoly_coeff_mem_symmetricAlgebraInvariants [Infinite k] (hB : B.Nondegenerate)
    (hBs : ∀ x y, B x y = B y x) (hBinv : ∀ g x y, B (Ad g x) (Ad g y) = B x y)
    (hAd : ∀ g, ∃ u : (Matrix n n k)ˣ, ∀ x, φ (Ad g x) = u * φ x * (↑u⁻¹ : Matrix n n k)) (i : ℕ) :
    (genericMatrix φ hB).charpoly.coeff i ∈ Ad.symmetricAlgebraInvariants := by
  refine (Ad.mem_symmetricAlgebraInvariants _).2 fun g ↦ ?_
  obtain ⟨u, hu⟩ := hAd g
  have hg : Function.Surjective (Ad g) := LinearMap.injective_iff_surjective.1 <|
    (injective_iff_map_eq_zero _).2 fun x hx ↦ (B.toDual hB).map_eq_zero_iff.1 <|
      LinearMap.ext fun y ↦ by rw [LinearMap.BilinForm.toDual_def, ← hBinv g, hx]; simp
  let U := Units.map (algebraMap k (SymmetricAlgebra k 𝔤)).mapMatrix.toMonoidHom u
  -- `U` is defined by applying the algebra map to the entries of `u` and of its inverse.
  have hU : U.val = u.val.map (algebraMap k (SymmetricAlgebra k 𝔤)) := rfl
  have hU' : U⁻¹.val = u⁻¹.val.map (algebraMap k (SymmetricAlgebra k 𝔤)) := rfl
  have h : (genericMatrix φ hB).map (SymmetricAlgebra.map k (Ad g)) =
      U⁻¹.val * genericMatrix φ hB * U.val := by
    refine matrix_ext_of_lift fun f ↦ ?_
    obtain ⟨y, rfl⟩ := (B.toDual hB).surjective f
    obtain ⟨y, rfl⟩ := hg y
    have hy (x) : B.toDual hB (Ad g y) (Ad g x) = B y x := by
      rw [LinearMap.BilinForm.toDual_def, hBinv]
    rw [genericMatrix_map_map_lift hB hBs hy, Matrix.map_mul, Matrix.map_mul, hU, hU',
      map_algebraMap_map_lift, map_algebraMap_map_lift, genericMatrix_map_lift hB hBs (y := Ad g y)
        fun x ↦ B.toDual_def hB, hu, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul,
      Units.inv_mul_cancel_right]
  rw [symmetricAlgebra_apply, ← AlgHom.coe_toRingHom, ← Polynomial.coeff_map,
    ← Matrix.charpoly_map, AlgHom.coe_toRingHom, h, Matrix.coe_units_inv,
    Matrix.charpoly_units_conj']

/-- The coefficients of the characteristic polynomial of the generic matrix are invariant under `𝔤`,
which acts on the matrix by commutators with constant matrices. -/
private theorem charpoly_coeff_mem_lieInvariants [Infinite k] (hB : B.Nondegenerate)
    (hBs : ∀ x y, B x y = B y x) (hBL : ∀ x y z : 𝔤, B ⁅x, y⁆ z = -B y ⁅x, z⁆) (i : ℕ) :
    (genericMatrix φ hB).charpoly.coeff i ∈ lieInvariants k 𝔤 𝔤 := by
  refine mem_lieInvariants.2 fun x ↦
    Derivation.map_charpoly_coeff_eq_zero_of_map_eq_mul_sub_mul _
      (B := -(φ x).map (algebraMap k _)) (matrix_ext_of_lift fun f ↦ ?_) i
  obtain ⟨y, rfl⟩ := (B.toDual hB).surjective f
  rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, Matrix.map_sub _ (map_sub _),
    Matrix.map_mul, Matrix.map_mul, map_algebraMap_map_lift,
    genericMatrix_map_lift hB hBs (y := y) fun x ↦ B.toDual_def hB,
    ← LieRing.of_associative_ring_bracket]
  refine Matrix.ext fun i j ↦ .trans ?_ (congr_fun₂ (lie_skew (φ y) (φ x)) i j)
  simp [genericMatrix, LinearMap.BilinForm.toDual_def, hBs y, hBL, apply_entryMatrix]

/-- If `r` is the orthogonal projection onto `𝔞`, then every linear form on `𝔞` is `B x` for some
`x ∈ 𝔞`. -/
private theorem exists_forall_eq_of_projection (hB : B.Nondegenerate) {𝔞 : Submodule k 𝔤}
    {r : 𝔤 →ₗ[k] 𝔞} (hr : ∀ x ∈ 𝔞, ∀ y, B x (r y) = B x y) (f : Module.Dual k 𝔞) :
    ∃ x ∈ 𝔞, ∀ y : 𝔞, f y = B x y := by
  let b : 𝔞 →ₗ[k] Module.Dual k 𝔞 := B.compl₁₂ 𝔞.subtype 𝔞.subtype
  have hb : Function.Injective b := (injective_iff_map_eq_zero b).2 fun x hx ↦
    Subtype.ext <| (B.toDual hB).map_eq_zero_iff.1 <| LinearMap.ext fun y ↦ by
      simpa [b, LinearMap.BilinForm.toDual_def, hr x x.property] using LinearMap.congr_fun hx (r y)
  obtain ⟨x, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hb f
  exact ⟨x, x.property, fun y ↦ rfl⟩

/-- Let `𝔞` be an abelian subspace of `𝔤`, with orthogonal projection `r` for the trace form `B`. If
the image `J` of a subalgebra of `S(𝔤)` contains the coefficients of the characteristic polynomial
of the generic matrix, then the generators of `S(𝔞)` are integral over `J`. -/
private theorem isIntegral_ι_of_charpoly_coeff_mem [Infinite k] (hB : B.Nondegenerate)
    (hφB : ∀ x y, B x y = (φ x * φ y).trace) {𝔞 : Submodule k 𝔤}
    (h𝔞 : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) {r : 𝔤 →ₗ[k] 𝔞}
    (hr : ∀ x ∈ 𝔞, ∀ y, B x (r y) = B x y) {S : Subalgebra k (SymmetricAlgebra k 𝔤)}
    (hS : ∀ i, (genericMatrix φ hB).charpoly.coeff i ∈ S) (x : 𝔞) :
    IsIntegral (S.map (SymmetricAlgebra.map k r)) (SymmetricAlgebra.ι k 𝔞 x) := by
  let J := S.map (SymmetricAlgebra.map k r)
  let A := (genericMatrix φ hB).map (SymmetricAlgebra.map k r)
  let C := (φ x).map (algebraMap k (SymmetricAlgebra k 𝔞))
  have hA {y} (hy : y ∈ 𝔞) {f : Module.Dual k 𝔞} (hf : ∀ z : 𝔞, f z = B y z) :
      A.map (SymmetricAlgebra.lift f) = φ y :=
    genericMatrix_map_map_lift hB (fun x y ↦ by rw [hφB, hφB, trace_mul_comm])
      fun z ↦ by rw [hf, hr y hy]
  have hAint : IsIntegral J A := isIntegral_of_isIntegral_charpoly_coeff _ fun i ↦ by
    have h : SymmetricAlgebra.map k r ((genericMatrix φ hB).charpoly.coeff i) =
        A.charpoly.coeff i := by
      rw [← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, ← Matrix.charpoly_map,
        AlgHom.coe_toRingHom]
    rw [← h]
    exact isIntegral_algebraMap (x := (⟨_, _, hS i, rfl⟩ : J))
  have hCint : IsIntegral J C :=
    ((Algebra.IsIntegral.isIntegral (R := k) (φ x)).map
      (Algebra.ofId k (SymmetricAlgebra k 𝔞)).mapMatrix).tower_top
  -- `A` commutes with the constant matrix `C`, and `x` is the trace of the product.
  have hcomm : Commute A C := matrix_ext_of_lift fun f ↦ by
    obtain ⟨y, hy, hfy⟩ := exists_forall_eq_of_projection hB hr f
    have h := congr_arg φ (h𝔞 y hy x x.property)
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_zero, sub_eq_zero] at h
    rw [Matrix.map_mul, Matrix.map_mul, hA hy hfy, map_algebraMap_map_lift, h]
  have hprod : IsIntegral J (A * C) :=
    IsIntegral.of_mem_of_fg _ (Set.Finite.fg_adjoin_of_pairwise_commute (s := {A, C})
      (by simp) (by simp [Set.pairwise_insert, hcomm, hcomm.symm]) (by simp [hAint, hCint])) _
      (mul_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)))
  convert isIntegral_trace hprod
  refine eq_of_forall_lift_apply_eq fun f ↦ ?_
  obtain ⟨y, hy, hfy⟩ := exists_forall_eq_of_projection hB hr f
  rw [SymmetricAlgebra.lift_ι_apply, hfy, hφB, AddMonoidHom.map_trace, Matrix.map_mul,
    hA hy hfy, map_algebraMap_map_lift]

omit [FiniteDimensional k 𝔤] in
/-- **Polar restrictions from a trace form.** Let `φ` be a matrix representation of `𝔤` with
nondegenerate trace form `B`, such that each `g ∈ K` acts on `𝔤` through conjugation by an
invertible matrix. Let `r` be the orthogonal projection onto an abelian subspace `𝔞`, and `π` an
endomorphism of `𝔤` such that every element orthogonal to the kernel of `π` has a `K`-translate in
`𝔞`. Then `r`, `π` is a polar restriction. -/
theorem isPolarRestriction_of_trace [Infinite k]
    (hB : B.Nondegenerate) (hφB : ∀ x y, B x y = (φ x * φ y).trace)
    (hAd : ∀ g, ∃ u : (Matrix n n k)ˣ, ∀ x, φ (Ad g x) = u * φ x * (↑u⁻¹ : Matrix n n k))
    {𝔞 : Submodule k 𝔤} (h𝔞 : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0)
    {r : 𝔤 →ₗ[k] 𝔞} (hr : ∀ x ∈ 𝔞, ∀ y, B x (r y) = B x y) {π : 𝔤 →ₗ[k] 𝔤}
    (hπ : ∀ y, (∀ x, π x = 0 → B y x = 0) → ∃ g, Ad g y ∈ 𝔞) :
    IsPolarRestriction Ad r π := by
  have : FiniteDimensional k 𝔤 := .of_injective φ.toLinearMap <|
    (injective_iff_map_eq_zero _).2 fun x hx ↦ hB.1 x fun y ↦ by
      rw [hφB, show φ x = 0 from hx, zero_mul, trace_zero]
  have hBs (x y) : B x y = B y x := by rw [hφB, hφB, trace_mul_comm]
  have hBinv (g x y) : B (Ad g x) (Ad g y) = B x y := by
    obtain ⟨u, hu⟩ := hAd g
    rw [hφB, hφB, hu, hu, mul_assoc, mul_assoc, mul_assoc, Units.inv_mul_cancel_left,
      ← mul_assoc (φ x), trace_mul_comm, mul_assoc, Units.inv_mul, mul_one]
  have hBL (x y z : 𝔤) : B ⁅x, y⁆ z = -B y ⁅x, z⁆ := by
    rw [hφB, hφB, LieHom.map_lie, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc,
      trace_mul_comm, mul_assoc (φ y), mul_assoc (φ y), neg_sub]
  refine ⟨⟨fun p ↦ ?_⟩, fun p hp ↦ eq_of_forall_lift_apply_eq fun f ↦ ?_⟩
  · induction p using SymmetricAlgebra.induction with
    | algebraMap a => exact (isIntegral_algebraMap (R := k)).tower_top
    | add x y hx hy => exact hx.add hy
    | mul x y hx hy => exact hx.mul hy
    | ι x =>
      exact isIntegral_ι_of_charpoly_coeff_mem hB hφB h𝔞 hr (fun i ↦ mem_adjointInvariants.2
        ⟨charpoly_coeff_mem_symmetricAlgebraInvariants hB hBs hBinv hAd i,
          charpoly_coeff_mem_lieInvariants hB hBs hBL i⟩) x
  · -- `f ∘ π` is `B y` for some `y`, and a translate of `y` lies in `𝔞`.
    let y := (B.toDual hB).symm (f ∘ₗ π)
    have hy (x) : B y x = f (π x) := B.apply_toDual_symm_apply (hB := hB) _ x
    obtain ⟨g, hg⟩ := hπ y fun x hx ↦ by rw [hy, hx, map_zero]
    have h : f ∘ₗ π = (B (Ad g y) ∘ₗ 𝔞.subtype) ∘ₗ r ∘ₗ Ad g :=
      LinearMap.ext fun x ↦ by simp [hr _ hg, hBinv, hy]
    rw [SymmetricAlgebra.lift_map_apply, h, ← SymmetricAlgebra.lift_map_apply,
      ← SymmetricAlgebra.map_comp_map, AlgHom.comp_apply, ← symmetricAlgebra_apply, hp, map_zero,
      map_zero]

end TauCeti.GKModule
