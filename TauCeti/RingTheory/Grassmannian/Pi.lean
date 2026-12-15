/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
public import TauCeti.RingTheory.Grassmannian.Basic

/-!
# Direct sums of finite families of points of Grassmannians

Let `(M i)` be a finite family of modules over a commutative ring `R`. A point `N i` of
`G(q i, M i; R)` is a submodule of `M i` whose quotient is finite projective of constant rank
`q i`. For a family of such points, the product submodule `∏ i, N i` of `∀ i, M i` has quotient
`∀ i, M i ⧸ N i`, which is finite projective of constant rank `∑ i, q i`. This gives the
direct-sum map

```text
∏ i, G(q i, M i; R) → G(∑ i, q i, ∀ i, M i; R),  (N i)ᵢ ↦ ∏ i, N i,
```

which is injective. Its image consists of the points `P` stable under the coordinate idempotents
`x ↦ Pi.single i (x i)` whose summands `{x | Pi.single i x ∈ P}` have quotients of the prescribed
ranks `q i`. Stability alone only fixes the sum of these ranks: for two copies of `R²` and
`q = (1, 1)`, the stable point `R² × 0` has summand quotients of ranks `0` and `2`.

Over an `R`-algebra `A`, the same construction, transported along
`A ⊗[R] (∀ i, M i) ≃ ∀ i, A ⊗[R] M i` (`TensorProduct.piRight`), gives a map
`∏ i, G(q i, A ⊗[R] M i; A) → G(∑ i, q i, A ⊗[R] (∀ i, M i); A)` which commutes with base change
along `R`-algebra maps `A → B`. It is the natural transformation of Grassmannian functors
underlying the direct-sum morphism from a finite product of Grassmannian schemes to the
Grassmannian scheme of the total module (`TauCeti.AlgebraicGeometry.flagGrassmannianProductPiHom`).
This is the finite-family version of the binary direct sum `Module.Grassmannian.prod`.

## Main definitions

* `Module.Grassmannian.pi`: the direct sum `∏ i, N i` of a finite family of points, a point of
  `G(∑ i, q i, ∀ i, M i; R)`.
* `Module.Grassmannian.piBaseChange`: the direct sum of a finite family of points over an
  `R`-algebra `A`, a point of `G(∑ i, q i, A ⊗[R] (∀ i, M i); A)`.

## Main results

* `Module.Grassmannian.pi_inj`, `Module.Grassmannian.piBaseChange_inj`: the direct-sum maps are
  injective.
* `Module.Grassmannian.comap_single_toSubmodule_pi`: the `i`th summand of `∏ j, N j` is `N i`.
* `Module.Grassmannian.exists_pi_eq_iff`: the image of the direct-sum map is the locus stable
  under the coordinate idempotents with summands of the prescribed ranks.
* `Module.Grassmannian.map_piBaseChange`: the direct sum of points commutes with base change.

## References

* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), §2.3.15, for the direct-sum embedding of products of
  Grassmannians of lattices.
-/

public section

universe u v w w'

open TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {ι : Type w} [Fintype ι] {M : ι → Type v}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {q : ι → ℕ}

section Pi

/-- **The direct sum of a finite family of points.** For points `N i` of `G(q i, M i; R)`, the
product submodule `∏ i, N i ⊆ ∀ i, M i`, whose quotient `∀ i, M i ⧸ N i` has rank `∑ i, q i`. -/
noncomputable def pi (N : ∀ i, G(q i, M i; R)) : G(∑ i, q i, ∀ i, M i; R) :=
  ofSurjective (LinearMap.piMap fun i ↦ (N i).toSubmodule.mkQ)
    (by
      rw [LinearMap.coe_piMap]
      exact Function.Surjective.piMap fun i ↦ (N i).toSubmodule.mkQ_surjective) fun p ↦ by
      rw [rankAtStalk_pi, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ (N i).rankAtStalk_eq p

/-- The direct sum of a family of points is the product submodule. -/
@[simp]
theorem toSubmodule_pi (N : ∀ i, G(q i, M i; R)) :
    (pi N).toSubmodule = Submodule.pi Set.univ fun i ↦ (N i).toSubmodule := by
  ext x
  simp [pi, Submodule.mem_pi, funext_iff]

/-- A vector of `∀ i, M i` lies in the direct sum of the points `N i` exactly when each of its
components lies in the corresponding point. -/
theorem mem_pi_iff {N : ∀ i, G(q i, M i; R)} {x : ∀ i, M i} :
    x ∈ (pi N).toSubmodule ↔ ∀ i, x i ∈ (N i).toSubmodule := by
  simp [Submodule.mem_pi]

/-- The `i`th summand of the direct sum of the points `N j` is `N i`. -/
theorem comap_single_toSubmodule_pi [DecidableEq ι] (N : ∀ i, G(q i, M i; R)) (i : ι) :
    (pi N).toSubmodule.comap (LinearMap.single R M i) = (N i).toSubmodule := by
  rw [toSubmodule_pi]
  exact le_antisymm (fun x hx ↦ by simpa using (Submodule.mem_pi.1 hx) i trivial)
    (Submodule.le_comap_single_pi fun j ↦ (N j).toSubmodule)

/-- A vector supported at `i` lies in the direct sum of the points `N j` exactly when its value
lies in `N i`. -/
theorem single_mem_pi_iff [DecidableEq ι] {N : ∀ i, G(q i, M i; R)} {i : ι} {x : M i} :
    Pi.single i x ∈ (pi N).toSubmodule ↔ x ∈ (N i).toSubmodule := by
  rw [← comap_single_toSubmodule_pi N i, Submodule.mem_comap, LinearMap.coe_single]

/-- **The direct-sum map is injective.** -/
@[simp]
theorem pi_inj {N N' : ∀ i, G(q i, M i; R)} : pi N = pi N' ↔ N = N' := by
  classical
  refine ⟨fun h ↦ funext fun i ↦ Grassmannian.ext ?_, fun h ↦ h ▸ rfl⟩
  rw [← comap_single_toSubmodule_pi N i, ← comap_single_toSubmodule_pi N' i, h]

/-- **The image of the direct-sum map.** A point `P` of `G(∑ i, q i, ∀ i, M i; R)` is the direct
sum of a family of points of the `G(q i, M i; R)` exactly when it is stable under the coordinate
idempotents `x ↦ Pi.single i (x i)` and, for every `i`, the quotient of `M i` by the `i`th summand
`{x | Pi.single i x ∈ P}` of `P` has constant rank `q i`. Stability alone does not suffice: it
only makes the ranks of the summands add up to `∑ i, q i`. -/
theorem exists_pi_eq_iff [DecidableEq ι] (P : G(∑ i, q i, ∀ i, M i; R)) :
    (∃ N : ∀ i, G(q i, M i; R), pi N = P) ↔
      (∀ i, ∀ x ∈ P.toSubmodule, Pi.single i (x i) ∈ P.toSubmodule) ∧
        ∀ i p, rankAtStalk (R := R) (M i ⧸ P.toSubmodule.comap (LinearMap.single R M i)) p =
          q i := by
  refine ⟨?_, fun ⟨hP, hrank⟩ ↦ ?_⟩
  · rintro ⟨N, rfl⟩
    refine ⟨fun i x hx ↦ single_mem_pi_iff.2 (mem_pi_iff.1 hx i), fun i p ↦ ?_⟩
    rw [comap_single_toSubmodule_pi]
    exact (N i).rankAtStalk_eq p
  -- the summands `Q i` of `P`, whose product is `P` by stability
  let Q i := P.toSubmodule.comap (LinearMap.single R M i)
  have hPQ : P.toSubmodule = Submodule.pi Set.univ Q := by
    ext x
    refine ⟨fun hx i _ ↦ hP i x hx, fun hx ↦ ?_⟩
    rw [← Finset.univ_sum_single x]
    exact P.toSubmodule.sum_mem fun i _ ↦ hx i (Set.mem_univ i)
  -- `M i ⧸ Q i` is a direct summand of the finite projective module `(∀ i, M i) ⧸ P`
  let ι' i : M i ⧸ Q i →ₗ[R] (∀ i, M i) ⧸ P.toSubmodule :=
    (Q i).mapQ P.toSubmodule (LinearMap.single R M i) le_rfl
  let s i : (∀ i, M i) ⧸ P.toSubmodule →ₗ[R] M i ⧸ Q i :=
    P.toSubmodule.mapQ (Q i) (LinearMap.proj i) fun x hx ↦ hP i x hx
  have hs i : s i ∘ₗ ι' i = LinearMap.id := by
    ext x
    simp only [s, ι', LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply]
    -- neither `simp` nor `rw` rewrites the outer `mapQ` with `Submodule.mapQ_apply`; that lemma
    -- holds by `rfl`, so the remaining step `[Pi.single i x i] = [x]` is closed up to it
    exact congrArg Submodule.Quotient.mk (Pi.single_eq_same i x)
  refine ⟨fun i ↦
    { toSubmodule := Q i
      finite_quotient := Module.Finite.of_surjective (s i)
        (LinearMap.surjective_of_comp_eq_id (ι' i) (s i) (hs i))
      projective_quotient := Module.Projective.of_split (ι' i) (s i) (hs i)
      rankAtStalk_eq := hrank i }, Grassmannian.ext ?_⟩
  rw [toSubmodule_pi]
  exact hPQ.symm

end Pi

section BaseChange

variable [DecidableEq ι] {A : Type w'} [CommRing A] [Algebra R A]

/-- **The direct sum of a finite family of points over an `R`-algebra `A`.** For points `N i` of
`G(q i, A ⊗[R] M i; A)`, the direct sum `∏ i, N i`, transported to a point of
`G(∑ i, q i, A ⊗[R] (∀ i, M i); A)` along `A ⊗[R] (∀ i, M i) ≃ ∀ i, A ⊗[R] M i`. -/
noncomputable def piBaseChange (N : ∀ i, G(q i, A ⊗[R] M i; A)) :
    G(∑ i, q i, A ⊗[R] (∀ i, M i); A) :=
  (piRight R A A M).symm.grassmannianCongr (pi N)

/-- The direct sum of a family of points over `A` is the inverse image of the product submodule
under `A ⊗[R] (∀ i, M i) ≃ ∀ i, A ⊗[R] M i`. -/
theorem toSubmodule_piBaseChange (N : ∀ i, G(q i, A ⊗[R] M i; A)) :
    (piBaseChange N).toSubmodule =
      (Submodule.pi Set.univ fun i ↦ (N i).toSubmodule).comap (piRight R A A M).toLinearMap := by
  rw [piBaseChange, LinearEquiv.toSubmodule_grassmannianCongr_apply, toSubmodule_pi,
    Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]

/-- A vector of `A ⊗[R] (∀ i, M i)` lies in the direct sum of the points `N i` exactly when each
of its components lies in the corresponding point. -/
@[simp]
theorem mem_piBaseChange_iff {N : ∀ i, G(q i, A ⊗[R] M i; A)} {x : A ⊗[R] (∀ i, M i)} :
    x ∈ (piBaseChange N).toSubmodule ↔ ∀ i, piRight R A A M x i ∈ (N i).toSubmodule := by
  simp [toSubmodule_piBaseChange, Submodule.mem_pi]

/-- **The direct-sum map over `A` is injective.** -/
@[simp]
theorem piBaseChange_inj {N N' : ∀ i, G(q i, A ⊗[R] M i; A)} :
    piBaseChange N = piBaseChange N' ↔ N = N' := by
  rw [piBaseChange, piBaseChange, Equiv.apply_eq_iff_eq, pi_inj]

variable {B : Type w'} [CommRing B] [Algebra R B]

/-- **Naturality of the direct sum of points.** The direct sum of a finite family of points
commutes with base change along an `R`-algebra map `f : A → B`. -/
@[simp]
theorem map_piBaseChange (f : A →ₐ[R] B) (N : ∀ i, G(q i, A ⊗[R] M i; A)) :
    map f (piBaseChange N) = piBaseChange fun i ↦ map f (N i) := by
  -- both are points of the same Grassmannian, so one inclusion suffices
  refine eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_piBaseChange_iff] at hx ⊢
  intro i
  rw [piRight_rTensor A]
  exact rTensor_mem_map f (hx i)

end BaseChange

end Module.Grassmannian
