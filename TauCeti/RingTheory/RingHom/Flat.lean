/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.TensorProduct.Maps

import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import TauCeti.RingTheory.Flat.Pi

/-!
# Flat ring homomorphisms

A commutative square whose horizontal maps are isomorphisms transports flatness after
localizing the targets at corresponding submonoids
(`RingHom.flat_localization_comp_iff_of_ringEquiv`). Applied at corresponding primes, this lets
symmetry arguments reduce flatness of a morphism to flatness at one point. A map out of a
localization is flat if and only if its restriction to the original ring is
(`RingHom.flat_comp_algebraMap_iff_of_isLocalization`).

The file also states the equational criterion for flatness for a ring homomorphism
`g : A →+* B`, without an `Algebra A B` instance
(`RingHom.Flat.exists_eq_sum_mul_of_sum_mul_eq_zero`). This form applies to endomorphisms such
as Frobenius, where `B = A` already carries its own `A`-module structure. It is deduced from
`Module.Flat.isTrivialRelation_of_sum_smul_eq_zero`.

Since a relation involves only finitely many elements, the equational criterion also shows that
flatness of `f : A →+* B` is detected on subrings `A' ⊆ A` and `B' ⊆ B` with `f(A') ⊆ B'`
containing any prescribed finite sets (`RingHom.Flat.of_forall_finite_exists_restrict`).
For the map `R ⧸ (t) → D ⧸ (t)` induced by `f : R →+* D`, the criterion is restated on
representatives in `R` and `D` as divisibility conditions
(`Ideal.flat_quotientMap_span_singleton_iff`).

A map into a finite product is flat iff each of its components is (`TauCeti.flat_pi_iff`,
with `RingHom.Flat.of_pi` for any index type); the underlying identification with flatness of
the product module is `TauCeti.flat_pi_iff_module`. The projections of a product of two rings are
flat (`RingHom.Flat.fst`, `RingHom.Flat.snd`).

A flat module over `A` on which `S` acts through a flat ring map `S →+* A` is flat over `S`
(`Module.Flat.of_flat_of_smul_eq`), again without an `Algebra S A` instance.

If the multiplication map `S ⊗[R] S → S` is flat, then so is the multiplication map
`S ⊗[R] T → T` of every `S`-algebra `T` (`RingHom.Flat.mulLeft`).

## References

* [Stacks: Equational criterion for flatness](https://stacks.math.columbia.edu/tag/00HK)
-/

public section

namespace RingHom

variable {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']

/-- A ring homomorphism out of a localization `S` of `R` is flat if and only if its restriction to
`R` is. -/
theorem flat_comp_algebraMap_iff_of_isLocalization [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] {g : S →+* R'} : (g.comp (algebraMap R S)).Flat ↔ g.Flat := by
  algebraize [g, g.comp (algebraMap R S)]
  exact (Module.flat_iff_of_isLocalization S M R').symm

/-- A commutative square `eS ∘ f = g ∘ eR` whose horizontal maps are ring isomorphisms
transports flatness after localizing the targets at corresponding submonoids: if `M.map eS = M'`,
`T` is a localization of `S` at `M` and `T'` is a localization of `S'` at `M'`, then `S → T` after
`f` is flat exactly when `S' → T'` after `g` is. -/
theorem flat_localization_comp_iff_of_ringEquiv {T T' : Type*} [CommRing T] [CommRing T']
    [Algebra S T] [Algebra S' T'] (f : R →+* S) (g : R' →+* S') (eR : R ≃+* R') (eS : S ≃+* S')
    (h : eS.toRingHom.comp f = g.comp eR.toRingHom) {M : Submonoid S} {M' : Submonoid S'}
    [IsLocalization M T] [IsLocalization M' T'] (hM : M.map eS = M') :
    ((algebraMap S T).comp f).Flat ↔ ((algebraMap S' T').comp g).Flat := by
  let e := IsLocalization.ringEquivOfRingEquiv T T' eS hM
  have he : e.toRingHom.comp ((algebraMap S T).comp f) =
      ((algebraMap S' T').comp g).comp eR.toRingHom := by
    ext x
    exact (IsLocalization.ringEquivOfRingEquiv_eq hM (f x)).trans
      (congrArg (algebraMap S' T') (RingHom.congr_fun h x))
  rw [← Flat.comp_iff_of_bijective_left (g := e.toRingHom) e.bijective, he,
    Flat.comp_iff_of_bijective_right eR.bijective]

/-- **Equational criterion for flatness** of a ring homomorphism: if `g : A →+* B` is flat, every
relation `∑ⱼ g (fⱼ) xⱼ = 0` in `B` is trivial, that is, `xⱼ = ∑ᵢ g (aⱼᵢ) yᵢ` for some `aⱼᵢ ∈ A` and
`yᵢ ∈ B` with `∑ⱼ fⱼ aⱼᵢ = 0` for every `i`. -/
@[stacks 00HK]
theorem Flat.exists_eq_sum_mul_of_sum_mul_eq_zero {A B : Type*} [CommRing A] [CommRing B]
    {g : A →+* B} (hg : g.Flat) {ι : Type*} [Fintype ι] {f : ι → A} {x : ι → B}
    (h : ∑ j, g (f j) * x j = 0) :
    ∃ (k : ℕ) (a : ι → Fin k → A) (y : Fin k → B),
      (∀ j, x j = ∑ i, g (a j i) * y i) ∧ ∀ i, ∑ j, f j * a j i = 0 := by
  algebraize [g]
  obtain ⟨k, a, y, hxy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A)
    (M := B) (f := f) (x := x) (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h)
  exact ⟨k, a, y, fun j ↦ by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hxy j, ha⟩

/-- **Flatness is detected on finitely generated pieces.** Let `f : A →+* B` be a ring
homomorphism such that any finite subsets `s ⊆ A` and `t ⊆ B` lie in subrings `A' ⊇ s` and
`B' ⊇ t` with `f(A') ⊆ B'` and the restriction `A' →+* B'` flat. Then `f` is flat. -/
theorem Flat.of_forall_finite_exists_restrict {A B σA σB : Type*} [CommRing A] [CommRing B]
    [SetLike σA A] [SubringClass σA A] [SetLike σB B] [SubringClass σB B] {f : A →+* B}
    (h : ∀ s : Set A, s.Finite → ∀ t : Set B, t.Finite → ∃ (A' : σA) (B' : σB)
      (hf : ∀ x ∈ A', f x ∈ B'), s ⊆ A' ∧ t ⊆ B' ∧ (f.restrict A' B' hf).Flat) :
    f.Flat := by
  algebraize [f]
  rw [← RingHom.algebraMap_toAlgebra f, RingHom.flat_algebraMap_iff]
  -- A relation `∑ f(aᵢ) xᵢ = 0` in `B` is trivial in a flat stage `A' → B'` containing its data.
  refine Module.Flat.of_forall_isTrivialRelation fun {l a x} hax ↦ ?_
  obtain ⟨A', B', hAB, hs, ht, hflat⟩ := h _ (Set.finite_range a) _ (Set.finite_range x)
  let a' : Fin l → A' := fun i ↦ ⟨a i, hs ⟨i, rfl⟩⟩
  let x' : Fin l → B' := fun i ↦ ⟨x i, ht ⟨i, rfl⟩⟩
  have h0 : ∑ i, f.restrict A' B' hAB (a' i) * x' i = 0 :=
    Subtype.ext (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, a', x'] using hax)
  obtain ⟨k, c, y, hxy, hc⟩ := hflat.exists_eq_sum_mul_of_sum_mul_eq_zero h0
  refine ⟨k, fun i j ↦ c i j, fun j ↦ y j, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, x'] using congrArg Subtype.val (hxy i)
  · simpa [a'] using congrArg Subtype.val (hc j)

end RingHom

namespace Ideal

/-- **Equational criterion for flatness modulo an element**, on representatives: for
`f : R →+* D` and `t ∈ R`, the induced map `R ⧸ (t) → D ⧸ (t)` is flat iff every relation
`∑ₖ f (aₖ) xₖ ≡ 0 mod f t` in `D` is trivial modulo `f t`, that is, `xₖ ≡ ∑ᵣ f (cₖᵣ) yᵣ mod f t`
for some `cₖᵣ ∈ R` and `yᵣ ∈ D` with `∑ₖ aₖ cₖᵣ ≡ 0 mod t` for every `r`. -/
theorem flat_quotientMap_span_singleton_iff {R D : Type*} [CommRing R] [CommRing D]
    (f : R →+* D) (t : R) :
    (quotientMap ((span {t}).map f) f le_comap_map).Flat ↔
      ∀ (l : ℕ) (a : Fin l → R) (x : Fin l → D), f t ∣ ∑ k, f (a k) * x k →
        ∃ (m : ℕ) (c : Fin l → Fin m → R) (y : Fin m → D),
          (∀ k, f t ∣ x k - ∑ r, f (c k r) * y r) ∧ ∀ r, t ∣ ∑ k, a k * c k r := by
  let I := Ideal.span {t}
  let J := I.map f
  let q := Ideal.quotientMap J f Ideal.le_comap_map
  let := q.toAlgebra
  have hI := Ideal.Quotient.mk_surjective (I := I)
  have hJ := Ideal.Quotient.mk_surjective (I := J)
  -- `RingHom.Flat q` is by definition flatness of `D ⧸ J` over `R ⧸ I` via `q.toAlgebra`.
  change Module.Flat (R ⧸ I) (D ⧸ J) ↔ _
  rw [Module.Flat.iff_forall_isTrivialRelation]
  simp_rw [hI.comp_left.forall, hJ.comp_left.forall, Module.IsTrivialRelation,
    hI.comp_left.comp_left.exists, hJ.comp_left.exists, Function.comp_apply,
    Algebra.smul_def, RingHom.algebraMap_toAlgebra, q, Ideal.quotientMap_mk, ← map_mul, ← map_sum,
    Ideal.Quotient.eq, Ideal.Quotient.eq_zero_iff_mem]
  simp [J, I, Ideal.map_span, Ideal.mem_span_singleton]

end Ideal

namespace TauCeti

/-- For the algebra structures induced by the components `f i`, flatness of
`RingHom.pi f : A →+* ∏ Bᵢ` is flatness of the product module `∏ Bᵢ`: the algebra structure
induced by `RingHom.pi f` is the product algebra structure. -/
theorem flat_pi_iff_module {ι : Type*} {A : Type*} {B : ι → Type*} [CommRing A]
    [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i) :
    letI (i : ι) : Algebra A (B i) := (f i).toAlgebra
    (RingHom.pi f).Flat ↔ Module.Flat A (∀ i, B i) :=
  Iff.rfl

end TauCeti

namespace RingHom

/-- Each component of a flat map into a product is flat. No finiteness of `ι` is needed. -/
theorem Flat.of_pi {ι : Type*} {A : Type*} {B : ι → Type*} [CommRing A] [∀ i, CommRing (B i)]
    {f : ∀ i, A →+* B i} (h : (RingHom.pi f).Flat) (i : ι) : (f i).Flat := by
  let _ (i : ι) : Algebra A (B i) := (f i).toAlgebra
  have := (TauCeti.flat_pi_iff_module f).mp h
  rw [← RingHom.algebraMap_toAlgebra (f i), RingHom.flat_algebraMap_iff]
  exact Module.Flat.of_pi i

/-- The first projection of a product of two commutative rings is flat. -/
theorem Flat.fst (A B : Type*) [CommRing A] [CommRing B] : (RingHom.fst A B).Flat := by
  -- The projection is the localization of `A × B` at the idempotent `(1, 0)`.
  let _ : Algebra (A × B) A := (RingHom.fst A B).toAlgebra
  have : IsLocalization.Away ((1, 0) : A × B) A := IsLocalization.away_fst
  exact IsLocalization.flat A (Submonoid.powers ((1, 0) : A × B))

/-- The second projection of a product of two commutative rings is flat. -/
theorem Flat.snd (A B : Type*) [CommRing A] [CommRing B] : (RingHom.snd A B).Flat := by
  -- The projection is the localization of `A × B` at the idempotent `(0, 1)`.
  let _ : Algebra (A × B) B := (RingHom.snd A B).toAlgebra
  have : IsLocalization.Away ((0, 1) : A × B) B := IsLocalization.away_snd
  exact IsLocalization.flat B (Submonoid.powers ((0, 1) : A × B))

end RingHom

namespace TauCeti

/-- A map into a finite product is flat iff each of its components is. The finiteness of `ι`
cannot be dropped in the reverse direction: over a non-coherent ring an infinite product of flat
modules need not be flat. -/
theorem flat_pi_iff {ι : Type*} [_root_.Finite ι] {A : Type*} {B : ι → Type*} [CommRing A]
    [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i) :
    (RingHom.pi f).Flat ↔ ∀ i, (f i).Flat := by
  refine ⟨_root_.RingHom.Flat.of_pi, fun h ↦ ?_⟩
  let _ (i : ι) : Algebra A (B i) := (f i).toAlgebra
  have (i : ι) : Module.Flat A (B i) := by
    rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact h i
  exact (flat_pi_iff_module f).mpr inferInstance

end TauCeti

/-- Let `S` act on a flat `A`-module `M` through a flat ring homomorphism `g : S →+* A`. Then `M`
is flat over `S`. This is `Module.Flat.trans` without an `Algebra S A` instance. -/
theorem Module.Flat.of_flat_of_smul_eq {S A M : Type*} [CommRing S] [CommRing A] (g : S →+* A)
    (hg : g.Flat) [AddCommMonoid M] [Module A M] [mS : Module S M] [Module.Flat A M]
    (hM : ∀ (r : S) (x : M), r • x = g r • x) : Module.Flat S M := by
  let : Algebra S A := g.toAlgebra
  have : Module.Flat S A := hg
  have : IsScalarTower S A M := .of_algebraMap_smul fun r x ↦ (hM r x).symm
  exact .trans S A M

open scoped TensorProduct in
/-- If the multiplication map `S ⊗[R] S → S` is flat, then so is the multiplication map
`S ⊗[R] T → T`, `s ⊗ t ↦ s • t`, of every `S`-algebra `T`. -/
theorem RingHom.Flat.mulLeft {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (h : (Algebra.TensorProduct.lmul' R (S := S)).Flat) (T : Type*) [CommRing T]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
    (Algebra.TensorProduct.mulLeft : S ⊗[R] T →ₐ[S] T).toRingHom.Flat := by
  -- By definition, `lmul'` is `lmul''` with the scalars restricted from `S` to `R`.
  have hl : (Algebra.TensorProduct.lmul'' R (S := S)).toRingHom =
      (Algebra.TensorProduct.lmul' R (S := S)).toRingHom := rfl
  have h' : (Algebra.TensorProduct.lmul'' R (S := S)).toRingHom.Flat := by rwa [hl]
  have hone (s : S) : Algebra.TensorProduct.lmul'' R (S := S) (1 ⊗ₜ[R] s) = s := by
    simpa using RingHom.congr_fun hl (1 ⊗ₜ[R] s)
  -- The map is the base change of `S ⊗[R] S → S` along `S → T`, up to isomorphisms. Mathlib's
  -- `RingHom.Flat.mapOfCompatibleSMul` would need `R`, `S` and `T` in one universe.
  have heq : (Algebra.TensorProduct.mulLeft : S ⊗[R] T →ₐ[S] T).toRingHom =
      (Algebra.TensorProduct.rid S S T).toAlgHom.toRingHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id S T)
          (Algebra.TensorProduct.lmul'' R (S := S))).toRingHom.comp
        ((Algebra.TensorProduct.cancelBaseChange R S S T S).symm.toAlgHom.toRingHom.comp
          (Algebra.TensorProduct.comm R S T).toAlgHom.toRingHom)) := by
    refine RingHom.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul s t => simp [hone, Algebra.smul_def]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [heq]
  refine .comp (.comp (.comp ?_ ?_) ?_) ?_
  · exact .of_bijective (Algebra.TensorProduct.comm R S T).bijective
  · exact .of_bijective (Algebra.TensorProduct.cancelBaseChange R S S T S).symm.bijective
  · exact .tensorProductMap (.of_bijective Function.bijective_id) h'
  · exact .of_bijective (Algebra.TensorProduct.rid S S T).bijective
