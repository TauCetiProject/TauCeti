/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.QuasiFinite.Parameter
import TauCeti.LinearAlgebra.LinearMap.Avoidance
import TauCeti.RingTheory.Derivation.FormallyEtale

/-!
# Simultaneous separating lifts in a prescribed congruence class

Let `R` be an infinite ring embedded in a field `K` (hence a domain), and let `A` be an
`R`-algebra. Suppose finitely many formally unramified `A`-algebras `Fᵢ` (for example
localizations of `A`) are finitely generated transcendental field extensions of `K` with
one-dimensional Kähler differentials. For any `a : A` and nonzero
`π : R`, there is a perturbation `a + π • b` that is a separating transcendental in every
`Fᵢ`. Thus a lift of a function on the special fibre of a model over a discrete valuation
ring can be made separating on all generic components without changing its reduction.
No perfectness assumption on `K` is needed, and `A` need not be a domain.

The proof uses the differential criterion for a separating element. A nonzero derivation
of a formally unramified `A`-algebra cannot vanish on `A`. One can then avoid the finitely many
kernels on the coset `a + πA`, because `R` is infinite and the differential modules are
torsion-free over `R`.

For a finite type algebra with a one-dimensional special fibre, the theorem
`exists_quasiFiniteAt_and_forall_isSeparable_adjoin` combines these lifts with a function
having finite zero fibre. The resulting coordinate is quasi-finite at the chosen closed
point and separating on every specified generic component field.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 4.1.2 (normalization).
* The Stacks Project, Lemma 55.8.2, https://stacks.math.columbia.edu/tag/0C2T.
-/

public section

noncomputable section

open KaehlerDifferential
open scoped IntermediateField

namespace TauCeti

variable {R K A ι : Type*} [CommRing R] [Infinite R]
  [Field K] [Algebra R K] [FaithfulSMul R K] [CommRing A] [Algebra R A]
  [Finite ι] (F : ι → Type*) [∀ i, Field (F i)]
  [∀ i, Algebra K (F i)] [∀ i, Algebra R (F i)] [∀ i, IsScalarTower R K (F i)]
  [∀ i, Algebra A (F i)] [∀ i, IsScalarTower R A (F i)]
  [∀ i, Algebra.EssFiniteType K (F i)] [∀ i, Algebra.Transcendental K (F i)]

/-- Let `R` be an infinite ring embedded in a field `K`, and let finitely many formally
unramified `A`-algebras `F i` (for example localizations of `A`) be finitely generated
transcendental field extensions of `K` with one-dimensional Kähler differentials `Ω[F i⁄K]`.
Then in a prescribed congruence class `a + π • A` modulo a nonzero `π : R` there is an element
whose image in every `F i` is transcendental and separating over `K`. This applies to the
generic component fields of an affine chart `Spec A` of a model of a smooth curve over a
discrete valuation ring. -/
theorem exists_forall_transcendental_and_isSeparable_adjoin_add_smul
    [∀ i, Algebra.FormallyUnramified A (F i)]
    (hdim : ∀ i, Module.finrank (F i) Ω[F i⁄K] = 1) (a : A) {π : R} (hπ : π ≠ 0) :
    ∃ b : A, ∀ i, Transcendental K (algebraMap A (F i) (a + π • b)) ∧
      Algebra.IsSeparable K⟮algebraMap A (F i) (a + π • b)⟯ (F i) := by
  have := IsDomain.of_faithfulSMul R K
  have (i : ι) : Module.IsTorsionFree R Ω[F i⁄K] := by
    have : Module.IsTorsionFree R (F i) :=
      Module.IsTorsionFree.trans K
    exact Module.IsTorsionFree.trans (F i)
  let f (i : ι) : A →ₗ[R] Ω[F i⁄K] :=
    ((D K (F i)).toLinearMap.restrictScalars R).comp
      (IsScalarTower.toAlgHom R A (F i)).toLinearMap
  -- `f i` is `D K (F i)` precomposed with the structure map `A → F i`.
  have hf (i : ι) (x : A) : f i x = D K (F i) (algebraMap A (F i) x) := rfl
  have hnonzero (i : ι) : ∃ x : A, f i x ≠ 0 := by
    by_contra! h
    have hzero : D K (F i) = 0 :=
      Derivation.eq_of_formallyUnramified (S := A) fun x ↦ (hf i x).symm.trans (h x)
    obtain ⟨y, hy, hsep⟩ := finrank_kaehlerDifferential_eq_one_iff.mp (hdim i)
    exact D_ne_zero_of_separating hy (DFunLike.congr_fun hzero y)
  have hπf (i : ι) : ∃ b : A, (π • f i) b ≠ -f i a := by
    by_cases ha : f i a = 0
    · obtain ⟨x, hx⟩ := hnonzero i
      exact ⟨x, by simpa only [LinearMap.smul_apply, ha, neg_zero] using smul_ne_zero hπ hx⟩
    · exact ⟨0, by rwa [map_zero, ne_comm, neg_ne_zero]⟩
  obtain ⟨b, hb⟩ := LinearMap.exists_forall_apply_ne (fun i ↦ π • f i) (fun i ↦ -f i a) hπf
  refine ⟨b, fun i ↦ transcendental_and_isSeparable_adjoin_of_D_ne_zero (hdim i) ?_⟩
  rw [← hf, map_add, map_smul, add_comm, Ne, ← eq_neg_iff_add_eq_zero]
  simpa only [LinearMap.smul_apply] using hb i

open Polynomial

omit [Infinite R] in
/-- Let `R` be a ring embedded in a field `K`, let `A` be a finite type `R`-algebra, and let
finitely many formally unramified `A`-algebras `F i` be finitely generated transcendental field
extensions of `K` with one-dimensional Kähler differentials `Ω[F i⁄K]`. Let `f : A → B` present
a special fibre: `f` is surjective, a nonzero base element `π` vanishes on `B`, the kernel of `f`
is contained in the ideal generated by base elements vanishing at the closed point `m`, and `B`
is Noetherian of dimension at most one. Then some `x : A` with `f x ∈ m` is a quasi-finite
coordinate at `m.comap f` whose image in every `F i` is transcendental and separating over `K`.
In particular this applies to affine charts of models of a smooth curve over a DVR. -/
theorem exists_quasiFiniteAt_and_forall_isSeparable_adjoin
    [Algebra.FiniteType R A] [∀ i, Algebra.FormallyUnramified A (F i)]
    {B : Type*} [CommRing B] [IsNoetherianRing B] [Algebra R B] [Ring.KrullDimLE 1 B]
    (f : A →ₐ[R] B) (hf : Function.Surjective f) {π : R} (hπ : π ≠ 0)
    (hπB : algebraMap R B π = 0) (m : Ideal B) [m.IsMaximal]
    (hker : RingHom.ker (f : A →+* B) ≤ ((m.comap (f : A →+* B)).under R).map (algebraMap R A))
    (hdim : ∀ i, Module.finrank (F i) Ω[F i⁄K] = 1) :
    ∃ x : A, f x ∈ m ∧
      (letI := (aeval (R := R) x).toAlgebra;
        Algebra.QuasiFiniteAt R[X] (m.comap (f : A →+* B))) ∧
      ∀ i, Transcendental K (algebraMap A (F i) x) ∧
        Algebra.IsSeparable K⟮algebraMap A (F i) x⟯ (F i) := by
  have := IsDomain.of_faithfulSMul R K
  have hπunit : ¬ IsUnit π := by
    intro h
    exact ‹m.IsMaximal›.ne_top (m.eq_top_of_isUnit_mem (hπB ▸ m.zero_mem) (h.map (algebraMap R B)))
  have : Infinite R := Infinite.of_injective _ (pow_injective_of_not_isUnit hπunit hπ)
  have : Algebra.FiniteType R B := .of_surjective f hf
  obtain ⟨y, hym, hdimB⟩ := m.exists_mem_krullDimLE_zero_quotient_span_singleton
  obtain ⟨a, rfl⟩ := hf y
  obtain ⟨b, hb⟩ := exists_forall_transcendental_and_isSeparable_adjoin_add_smul F hdim a hπ
  have hfx : f (a + π • b) = f a := by simp [Algebra.smul_def, hπB]
  have : Ring.KrullDimLE 0 (B ⧸ Ideal.span {f (a + π • b)}) := hfx ▸ hdimB
  have : IsArtinianRing (B ⧸ Ideal.span {f (a + π • b)}) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have : Algebra.QuasiFinite R (B ⧸ Ideal.span {f (a + π • b)}) :=
    Algebra.QuasiFinite.iff_finite_comap_preimage_singleton.mpr fun _ ↦ Set.toFinite _
  refine ⟨a + π • b, hfx ▸ hym, ?_, hb⟩
  exact f.quasiFiniteAt_aeval hf _ (m.comap (f : A →+* B))
    (by simpa only [Ideal.mem_comap, AlgHom.coe_toRingHom, hfx] using hym) hker

end TauCeti
