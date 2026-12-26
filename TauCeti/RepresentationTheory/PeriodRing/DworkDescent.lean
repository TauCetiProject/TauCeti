/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Dwork descent for framed period matrices

Given a matrix `U` over `B` satisfying the `M`-twisted invariance condition
`(M g).map (algebraMap R B) * U.map (g • ·) = U`, a frame `Q, L` over `A₀` and `Z` over `B` with
`Q * L = τ • 1` and `U * Z = ι (ι₀ E) • Q.map (ι.comp ι₀)`, and a factorization
`Z.map φ = C * V.map ι` with `C` `G`-fixed and `V ∈ GL_κ(A)`, Dwork's trick produces integral
matrices `W = (E • Q).map α * V⁻¹` and `W' = V * L.map α` over `A` satisfying
`W.map ι = U.map φ * C`, `W * W' = α (E * τ) • 1`, and the same `M`-twisted invariance condition
over `A`. When `M g = LinearMap.toMatrix e e (ρ g)`, such a factorization places every `a ⊗ₜ t` in
the `A`-span of `G`-invariants of `A ⊗[R] T`, and yields surjectivity of
`Representation.periodComparison` once the denominator `a` maps to a unit in `B`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progr. Math. 253 (2006), 459–496.
* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), 507–562.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Limit/CrystallineLimit.lean` (`New.Lift.uniform_period_bound`).
-/

public section

open Matrix Module Submodule TensorProduct
open scoped TensorProduct

namespace TauCeti

/-- An equivariant ring homomorphism `f : A →+* B` compatible with the `R`-algebra structures
pushes forward the `M`-twisted invariance equation `M.map (algebraMap R A) * X.map (g • ·) = X`
to `X.map f`. -/
theorem twistedInvariant_map {R G A B κ : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [SMul G A] [SMul G B] [Fintype κ]
    (f : A →+* B) (g : G) (hfR : ∀ r : R, f (algebraMap R A r) = algebraMap R B r)
    (hfG : ∀ a : A, f (g • a) = g • f a) {M : Matrix κ κ R} {X : Matrix κ κ A}
    (hX : M.map (algebraMap R A) * X.map (fun x : A ↦ g • x) = X) :
    M.map (algebraMap R B) * (X.map f).map (fun y : B ↦ g • y) = X.map f := by
  have h := congrArg (fun Y : Matrix κ κ A ↦ Y.map f) hX
  have hR : (f ∘ algebraMap R A) = algebraMap R B := funext hfR
  have hG : (f ∘ fun x : A ↦ g • x) = (fun y : B ↦ g • y) ∘ f := funext hfG
  simpa [Matrix.map_mul, Matrix.map_map, hR, hG] using h

end TauCeti

namespace Representation

/-- The diagonal `G`-action on `c • (e.baseChange A i)` expands in the base-change basis
`e.baseChange A` via `LinearMap.toMatrix e e (ρ g)`. -/
theorem map_smul_baseChange_basis {R G A T κ : Type*} [CommSemiring R] [Monoid G]
    [CommSemiring A] [Algebra R A] [MulSemiringAction G A] [SMulCommClass G R A] [AddCommMonoid T]
    [Module R T]
    [Fintype κ] [DecidableEq κ] (ρ : Representation R G T) (e : Basis κ R T) (g : G) (c : A)
    (i : κ) :
    TensorProduct.map (MulSemiringAction.toAlgHom R A g).toLinearMap (ρ g)
        (c • e.baseChange A i) =
      ∑ j, (algebraMap R A (LinearMap.toMatrix e e (ρ g) j i) * (g • c)) •
        e.baseChange A j := by
  have hbi : c • e.baseChange A i = c ⊗ₜ[R] e i := by simp [smul_tmul']
  rw [hbi, TensorProduct.map_tmul]
  simp only [AlgHom.toLinearMap_apply, MulSemiringAction.toAlgHom_apply]
  rw [← e.sum_repr (ρ g (e i)), tmul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Algebra.smul_def, smul_tmul', LinearMap.toMatrix_apply]

/-- If `W * W' = a • 1` over `A` has columns invariant under the `ρ`-twisted action, then `a ⊗ₜ t`
lies in the `A`-span of the `G`-invariants of `A ⊗[R] T`. -/
theorem tmul_mem_span_invariant_of_mul_eq_smul_one {R G A T κ : Type*} [CommSemiring R]
    [Monoid G] [CommSemiring A] [Algebra R A] [MulSemiringAction G A] [SMulCommClass G R A]
    [AddCommMonoid T] [Module R T] [Fintype κ] [DecidableEq κ] (ρ : Representation R G T)
    (e : Basis κ R T) {a : A}
    {W W' : Matrix κ κ A} (hW : W * W' = a • 1)
    (hinv : ∀ g : G,
      (LinearMap.toMatrix e e (ρ g)).map (algebraMap R A) * W.map (fun x : A ↦ g • x) = W)
    (t : T) :
    a ⊗ₜ[R] t ∈ Submodule.span A {x : A ⊗[R] T | ∀ g : G,
      TensorProduct.map (MulSemiringAction.toAlgHom R A g).toLinearMap (ρ g) x = x} := by
  let b : Basis κ A (A ⊗[R] T) := e.baseChange A
  let c : κ → A := W' *ᵥ fun j ↦ algebraMap R A (e.repr t j)
  have hcomb : a ⊗ₜ[R] t = ∑ k, c k • ∑ i, W i k • b i := by
    calc a ⊗ₜ[R] t
      _ = ∑ i, (a * algebraMap R A (e.repr t i)) • b i := by
          conv_lhs => rw [← e.sum_repr t]
          rw [tmul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [b, Algebra.smul_def, mul_comm, smul_tmul']
      _ = ∑ i, ∑ k, (W i k * c k) • b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := congrFun (congrArg (· *ᵥ fun j ↦ algebraMap R A (e.repr t j)) hW) i
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
            ← Matrix.mulVec_mulVec] at hi
          simp [← hi, c, Matrix.mulVec, dotProduct, Finset.sum_smul]
      _ = ∑ k, c k • ∑ i, W i k • b i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp [Finset.smul_sum, smul_smul, mul_comm]
  rw [hcomb]
  refine Submodule.sum_smul_mem _ _ fun k _ ↦ Submodule.subset_span fun g ↦ ?_
  rw [map_sum]
  simp_rw [b, map_smul_baseChange_basis ρ e g]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  simpa [Matrix.mul_apply] using congrArg (· • e.baseChange A j) (congrFun (congrFun (hinv g) j) k)

/-- Over a field `F`, if `W * W' = a • 1` satisfies `ρ`-twisted invariance over `A` and a
`G`-equivariant `f : A →ₐ[F] B` sends `a` to a unit, then `ρ.periodComparison B E` is surjective. -/
theorem periodComparison_surjective_of_mul_eq_smul_one {F E G A B V κ : Type*} [Field F]
    [CommSemiring E] [Monoid G] [CommSemiring A] [CommRing B] [Algebra F A] [Algebra F B]
    [Algebra E B] [SMulCommClass F E B] [MulSemiringAction G A] [MulSemiringAction G B]
    [SMulCommClass G F B] [SMulCommClass G E B] [AddCommGroup V] [Module F V] [Fintype κ]
    [DecidableEq κ] (ρ : Representation F G V) (e : Basis κ F V) (f : A →ₐ[F] B)
    (hf : ∀ (g : G) (x : A), f (g • x) = g • f x) {a : A} {W W' : Matrix κ κ A}
    (hW : W * W' = a • 1)
    (hinv : ∀ g : G,
      (LinearMap.toMatrix e e (ρ g)).map (algebraMap F A) * W.map (fun x : A ↦ g • x) = W)
    (ha : IsUnit (f a)) :
    Function.Surjective (ρ.periodComparison B E) := by
  obtain ⟨u, hu⟩ := ha
  refine LinearMap.surjective_of_one_tmul_mem_range (ρ.periodComparison B E) fun v ↦ ?_
  have hW_B : W.map f * W'.map f = f a • 1 := by
    simpa [map_mul, Matrix.map_smul' (hf := map_mul f)] using congrArg f.toRingHom.mapMatrix hW
  have hinv_B : ∀ g : G,
      (LinearMap.toMatrix e e (ρ g)).map (algebraMap F B) * (W.map f).map (fun x : B ↦ g • x) =
        W.map f :=
    fun g ↦ TauCeti.twistedInvariant_map f.toRingHom g f.commutes (hf g) (hinv g)
  have hmem : (1 : B) ⊗ₜ[F] v ∈ Submodule.span B {x : B ⊗[F] V | ∀ g : G,
      TensorProduct.map (MulSemiringAction.toAlgHom F B g).toLinearMap (ρ g) x = x} := by
    have h := Submodule.smul_mem _ (u⁻¹ : Bˣ).val
      (tmul_mem_span_invariant_of_mul_eq_smul_one ρ e hW_B hinv_B v)
    simpa [← hu, smul_tmul', smul_eq_mul] using h
  refine Submodule.span_le.mpr (fun x hx ↦ ?_) hmem
  exact ⟨1 ⊗ₜ ⟨x, ρ.mem_periodInvariants_iff.mpr fun g ↦ (ρ.periodAction_apply g x).trans (hx g)⟩,
    by simp⟩

end Representation

namespace TauCeti

/-- **Dwork's trick (map identity).** From `U * Z = ι (ι₀ E) • Q.map (ι.comp ι₀)`,
`Z.map φ = C * V.map ι`, and `ι ∘ α = φ ∘ ι ∘ ι₀`, the descended matrix `(E • Q).map α * V⁻¹`
maps under `ι` to `U.map φ * C`. -/
theorem dwork_framed_descent_map {A₀ A B κ : Type*} [Semiring A₀] [Semiring A] [Semiring B]
    [Fintype κ] [DecidableEq κ] (ι₀ : A₀ →+* A) (ι : A →+* B) (φ : B →+* B) (α : A₀ →+* A)
    (hφα : ι.comp α = φ.comp (ι.comp ι₀)) {U Z C : Matrix κ κ B} {Q : Matrix κ κ A₀}
    {V : (Matrix κ κ A)ˣ} {E : A₀}
    (hUZ : U * Z = ι (ι₀ E) • Q.map (ι.comp ι₀))
    (hZ : Z.map φ = C * (V : Matrix κ κ A).map ι) :
    ((E • Q).map α * (V⁻¹ : (Matrix κ κ A)ˣ).val).map ι = U.map φ * C := by
  have hmulV : ((E • Q).map α).map ι = U.map φ * C * (V : Matrix κ κ A).map ι := by
    rw [mul_assoc, ← hZ, ← Matrix.map_mul, hUZ]
    ext i j
    have hcomp : ∀ x : A₀, ι (α x) = φ (ι (ι₀ x)) := fun x ↦ RingHom.congr_fun hφα x
    simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hcomp]
  have hV : ((V : Matrix κ κ A).map ι) * ((V⁻¹ : (Matrix κ κ A)ˣ).val.map ι) = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv]
    simp
  rw [Matrix.map_mul, hmulV, mul_assoc, hV, mul_one]

/-- **Dwork's trick (product identity).** From `Q * L = τ • 1` over `A₀`, the framed matrices
`(E • Q).map α * V⁻¹` and `V * L.map α` over `A` multiply to `α (E * τ) • 1`. -/
theorem dwork_framed_descent_mul {A₀ A κ : Type*} [Semiring A₀] [Semiring A] [Fintype κ]
    [DecidableEq κ] (α : A₀ →+* A) {Q L : Matrix κ κ A₀} {V : (Matrix κ κ A)ˣ} {E τ : A₀}
    (hQL : Q * L = τ • 1) :
    ((E • Q).map α * (V⁻¹ : (Matrix κ κ A)ˣ).val) * ((V : Matrix κ κ A) * L.map α) =
      α (E * τ) • 1 := by
  have hQLα : Q.map α * L.map α = α τ • 1 := by
    simpa [map_mul, Matrix.map_smul' (hf := map_mul α)] using congrArg α.mapMatrix hQL
  simp [Matrix.map_smul' (hf := map_mul α), mul_assoc, hQLα, smul_smul, map_mul]

/-- **Dwork's trick (twisted `G`-invariance).** If `U` satisfies the `M`-twisted invariance
`(M g).map (algebraMap R B) * U.map (g • ·) = U`, `C` is `G`-fixed, `ι : A →ₐ[R] B` is injective
and `G`-equivariant, and `φ : B →+* B` is `G`-equivariant and fixes `algebraMap R B`, then the
descended matrix `(E • Q).map α * V⁻¹` satisfies the same `M`-twisted invariance over `A`. -/
theorem dwork_framed_descent_twistedInvariant {R G A₀ A B κ : Type*} [CommSemiring R] [Monoid G]
    [Semiring A₀] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] [MulSemiringAction G A]
    [MulSemiringAction G B] [Fintype κ] [DecidableEq κ] (ι₀ : A₀ →+* A) (ι : A →ₐ[R] B)
    (hinj : Function.Injective ι) (hιG : ∀ (g : G) (a : A), ι (g • a) = g • ι a)
    (φ : B →+* B) (hφR : ∀ r : R, φ (algebraMap R B r) = algebraMap R B r)
    (hφG : ∀ (g : G) (b : B), φ (g • b) = g • φ b)
    (α : A₀ →+* A) (hφα : ι.toRingHom.comp α = φ.comp (ι.toRingHom.comp ι₀))
    {M : G → Matrix κ κ R} {U Z C : Matrix κ κ B} {Q : Matrix κ κ A₀}
    {V : (Matrix κ κ A)ˣ} {E : A₀}
    (hUZ : U * Z = ι (ι₀ E) • Q.map (ι.toRingHom.comp ι₀))
    (hZ : Z.map φ = C * (V : Matrix κ κ A).map ι)
    (hU : ∀ g : G, (M g).map (algebraMap R B) * U.map (fun x : B ↦ g • x) = U)
    (hC : ∀ g : G, C.map (fun x : B ↦ g • x) = C) (g : G) :
    (M g).map (algebraMap R A) *
      ((E • Q).map α * (V⁻¹ : (Matrix κ κ A)ˣ).val).map (fun x : A ↦ g • x) =
      (E • Q).map α * (V⁻¹ : (Matrix κ κ A)ˣ).val := by
  set W : Matrix κ κ A := (E • Q).map α * (V⁻¹ : (Matrix κ κ A)ˣ).val
  have hmap : W.map ι = U.map φ * C :=
    dwork_framed_descent_map ι₀ ι.toRingHom φ α hφα hUZ hZ
  refine Matrix.map_injective hinj ?_
  dsimp only
  have hιR : (ι ∘ algebraMap R A) = algebraMap R B := funext ι.commutes
  have hιg : (ι ∘ fun x : A ↦ g • x) = (fun y : B ↦ g • y) ∘ ι := funext (hιG g)
  have hmap_g : (W.map (fun x : A ↦ g • x)).map ι = (U.map φ).map (fun y : B ↦ g • y) * C := by
    have hmul : (U.map φ * C).map (fun y : B ↦ g • y) =
        (U.map φ).map (fun y : B ↦ g • y) * C.map (fun y : B ↦ g • y) := by
      rw [← funext (MulSemiringAction.toRingHom_apply G B g)]
      exact Matrix.map_mul (f := MulSemiringAction.toRingHom G B g)
    rw [Matrix.map_map, hιg, ← Matrix.map_map, hmap, hmul, hC g]
  have hUg := twistedInvariant_map φ g hφR (hφG g) (hU g)
  rw [Matrix.map_mul, Matrix.map_map, hιR, hmap_g, hmap, ← mul_assoc, hUg]

end TauCeti
