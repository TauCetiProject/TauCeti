/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import TauCeti.RingTheory.Poisson.Basic

/-!
# Extension of a Poisson bracket to a completion

Let `i : P → A` be a homomorphism of commutative `R`-algebras with dense image into a complete
Hausdorff topological ring `A`, and let `P` carry the induced topology. A Poisson bracket `π` on
`P` for which `(f, g) ↦ i {f, g}` is jointly continuous extends to a Poisson bracket on `A`
(`TauCeti.PoissonBracket.extend`). The extension is jointly continuous, `i` is a Poisson
homomorphism, and the extension is the only bracket with these two properties, even among those
which are continuous only in each variable.

Joint continuity is what makes the values `{a, b}` at arbitrary `a` and `b` in `A` well defined.
The axioms of a Poisson bracket are closed conditions and pass to the closure.

## Main definitions

* `TauCeti.PoissonBracket.extend`: the extension of a continuous Poisson bracket.

## Main results

* `TauCeti.PoissonBracket.isPoissonHom_extend`: the extension restricts to the given bracket.
* `TauCeti.PoissonBracket.continuous_extend`: the extension is jointly continuous.
* `TauCeti.PoissonBracket.eq_extend`: uniqueness.
* `TauCeti.PoissonBracket.isPoissonHom_of_dense_adjoin`: to be a Poisson homomorphism can be tested
  on topological generators.
* `TauCeti.PoissonBracket.ext_of_dense_adjoin`: brackets which are continuous in each variable and
  agree on topological generators are equal.

## References

* N. Bourbaki, *General Topology*, III.6.5, Theorem I, for the extension of continuous bilinear
  maps, which is Mathlib's `IsDenseInducing.extend_Z_bilin`.
-/

public section

namespace TauCeti.PoissonBracket

variable {R P A : Type*} [CommRing R] [CommRing P] [Algebra R P] [CommRing A] [Algebra R A]

/-- **To be a Poisson homomorphism can be tested on topological generators of the source**, for a
continuous homomorphism to a Hausdorff ring and brackets which are continuous in the second
variable. -/
theorem isPoissonHom_of_dense_adjoin [TopologicalSpace P] [TopologicalSpace A] [T2Space A]
    {s : Set P} (hs : Dense (Algebra.adjoin R s : Set P)) {π : PoissonBracket R P}
    {ρ : PoissonBracket R A} {f : P →ₐ[R] A} (hf : Continuous f) (hπ : ∀ a, Continuous (π a))
    (hρ : ∀ a, Continuous (ρ a)) (h : ∀ a ∈ s, ∀ b ∈ s, f (π a b) = ρ (f a) (f b)) :
    IsPoissonHom π ρ f := by
  -- If the identity holds for `a` and all `b` in `s`, it holds for `a` and all `b`. Exchange the
  -- arguments to vary `a`.
  have hext (a : P) (ha : ∀ b ∈ s, f (π a b) = ρ (f a) (f b)) (b : P) :
      f (π a b) = ρ (f a) (f b) := by
    refine congrFun (Continuous.ext_on hs (hf.comp (hπ a)) ((hρ (f a)).comp hf) fun b hb ↦ ?_) b
    induction hb using Algebra.adjoin_induction with
    | mem b hb => exact ha b hb
    | algebraMap r => simp
    | add x y _ _ hx hy => simpa using congr($hx + $hy)
    | mul x y _ _ hx hy =>
      simp only [Function.comp_apply] at hx hy
      simp [hx, hy]
  refine isPoissonHom_iff.2 fun a ↦ hext a fun b hb ↦ ?_
  rw [← π.apply_skew, ← ρ.apply_skew, map_neg, hext b (h b hb) a]

/-- Poisson brackets on a Hausdorff ring `A` which are continuous in each variable and agree on a
set of topological generators are equal. -/
theorem ext_of_dense_adjoin [TopologicalSpace A] [T2Space A] {s : Set A}
    (hs : Dense (Algebra.adjoin R s : Set A)) {ρ ρ' : PoissonBracket R A}
    (hρ : ∀ a, Continuous (ρ a)) (hρ' : ∀ a, Continuous (ρ' a))
    (h : ∀ a ∈ s, ∀ b ∈ s, ρ a b = ρ' a b) : ρ = ρ' :=
  ext fun a b ↦
    (isPoissonHom_of_dense_adjoin (f := .id R A) hs continuous_id hρ hρ' h).map_apply a b

variable [TopologicalSpace P] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T2Space A] (π : PoissonBracket R P) {i : P →ₐ[R] A} (hi : IsDenseInducing i)

/-- The bracket of `P` followed by `i`, as a biadditive map. -/
private def compAddMonoidHom (π : PoissonBracket R P) (i : P →ₐ[R] A) : P →+ P →+ A :=
  AddMonoidHom.mk' (fun f ↦ (i : P →+ A).comp (π f : P →ₗ[R] P).toAddMonoidHom) fun f g ↦ by
    ext; simp

/-- The extension by continuity of the bracket of `P`, as a function of two variables. -/
private noncomputable def extendFun (π : PoissonBracket R P) (hi : IsDenseInducing i) :
    A × A → A :=
  (hi.prodMap hi).extend fun p : P × P ↦ i (π p.1 p.2)

variable (hπ : Continuous fun p : P × P ↦ i (π p.1 p.2))
include hπ

omit [IsTopologicalRing A] in
private theorem continuous_extendFun [IsTopologicalAddGroup A] :
    Continuous (extendFun π hi) :=
  IsDenseInducing.extend_Z_bilin (e := (i : P →+ A)) (f := (i : P →+ A)) hi hi
    (φ := compAddMonoidHom π i) hπ

omit [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] in
private theorem extendFun_apply (f g : P) : extendFun π hi (i f, i g) = i (π f g) :=
  (hi.prodMap hi).extend_eq hπ (f, g)

/-- The extension of a Poisson bracket `π` on `P` along a dense embedding `i : P → A` into a
complete Hausdorff topological ring, when `(f, g) ↦ i {f, g}` is continuous. -/
noncomputable def extend : PoissonBracket R A :=
  have hc := continuous_extendFun π hi hπ
  have hd := hi.dense
  ofBilinear
    (LinearMap.mk₂ R (fun a b ↦ extendFun π hi (a, b))
      (fun a a' b ↦ by
        refine hd.induction_on₃ (p := fun a a' b ↦
          extendFun π hi (a + a', b) = extendFun π hi (a, b) + extendFun π hi (a', b))
          (isClosed_eq (by fun_prop) (by fun_prop)) (fun f f' g ↦ ?_) a a' b
        simp only [← map_add, extendFun_apply π hi hπ]
        simp)
      (fun r a b ↦ by
        refine hd.induction_on₂ (p := fun a b ↦
          extendFun π hi (r • a, b) = r • extendFun π hi (a, b))
          (by
            simp only [Algebra.smul_def]
            exact isClosed_eq (by fun_prop) (by fun_prop)) (fun f g ↦ ?_) a b
        simp only [← map_smul, extendFun_apply π hi hπ]
        simp)
      (fun a b b' ↦ by
        refine hd.induction_on₃ (p := fun a b b' ↦
          extendFun π hi (a, b + b') = extendFun π hi (a, b) + extendFun π hi (a, b'))
          (isClosed_eq (by fun_prop) (by fun_prop)) (fun f g g' ↦ ?_) a b b'
        simp only [← map_add, extendFun_apply π hi hπ])
      fun r a b ↦ by
        refine hd.induction_on₂ (p := fun a b ↦
          extendFun π hi (a, r • b) = r • extendFun π hi (a, b))
          (by
            simp only [Algebra.smul_def]
            exact isClosed_eq (by fun_prop) (by fun_prop)) (fun f g ↦ ?_) a b
        simp only [← map_smul, extendFun_apply π hi hπ]
        simp)
    (fun a ↦ by
      refine hd.induction_on (p := fun a ↦ extendFun π hi (a, a) = 0) a
        (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ ?_
      simp [extendFun_apply π hi hπ])
    (fun a b c ↦ by
      refine hd.induction_on₃ (p := fun a b c ↦
        extendFun π hi (a, b * c) = b * extendFun π hi (a, c) + c * extendFun π hi (a, b))
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun f g h ↦ ?_) a b c
      simp only [← map_mul, extendFun_apply π hi hπ]
      simp)
    fun a b c ↦ by
      refine hd.induction_on₃ (p := fun a b c ↦
        extendFun π hi (a, extendFun π hi (b, c)) + extendFun π hi (b, extendFun π hi (c, a)) +
          extendFun π hi (c, extendFun π hi (a, b)) = 0)
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun f g h ↦ ?_) a b c
      simp only [extendFun_apply π hi hπ, ← map_add, π.jacobi, map_zero]

private theorem extend_apply_eq_extendFun (a b : A) :
    extend π hi hπ a b = extendFun π hi (a, b) :=
  ofBilinear_apply ..

/-- The extension of a Poisson bracket is jointly continuous. -/
theorem continuous_extend : Continuous fun p : A × A ↦ extend π hi hπ p.1 p.2 := by
  simpa only [extend_apply_eq_extendFun] using continuous_extendFun π hi hπ

/-- The extension of a Poisson bracket restricts to the given bracket. -/
@[simp]
theorem extend_apply_apply (f g : P) : extend π hi hπ (i f) (i g) = i (π f g) :=
  (extend_apply_eq_extendFun ..).trans (extendFun_apply π hi hπ f g)

/-- The embedding is a Poisson homomorphism to the extension. -/
theorem isPoissonHom_extend : IsPoissonHom π (extend π hi hπ) i :=
  isPoissonHom_iff.2 fun f g ↦ (extend_apply_apply π hi hπ f g).symm

/-- The extension is the only Poisson bracket which is continuous in each variable and for which the
embedding is a Poisson homomorphism. -/
theorem eq_extend {ρ : PoissonBracket R A} (hρ : ∀ a, Continuous (ρ a))
    (hi' : IsPoissonHom π ρ i) : ρ = extend π hi hπ :=
  ext_of_dense_adjoin (s := Set.range i) (hi.dense.mono Algebra.subset_adjoin) hρ
    (fun a ↦ (continuous_extend π hi hπ).comp (.prodMk_right a)) <| by
      rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
      rw [← hi'.map_apply, extend_apply_apply]

end TauCeti.PoissonBracket
