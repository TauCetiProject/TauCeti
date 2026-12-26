/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-!
# Projectivity of finitely generated modules is local, without finite presentation

Let `M` be a finitely generated module over a commutative ring `R`, not assumed to be finitely
presented. In general, freeness of `M_P` at one prime `P` does not spread out to a neighbourhood
of `P`, and `M` need not be projective when all its localizations at primes are free. This file
shows that both statements hold if `R → R_P` is injective, in particular over a domain.

Let `S` be a submonoid of `R` with `R → S⁻¹R` injective, and suppose that `S⁻¹M` has a finite basis.
After rescaling, the basis consists of the images of elements `v i` of `M`. These are linearly
independent over `R`, because `R → S⁻¹R` is injective, and the quotient of `M` by their span is a
finitely generated module whose localization at `S` vanishes, so it is killed by a single `r ∈ S`.
Hence the `v i` form a basis of `M_r` over `R_r`. The relations between generators of `M` play no
part, which is why no finite presentation is needed.

Consequently, for a finitely generated module `M` over a domain and `f ∈ R`, if `M_P` is free for
every prime `P` with `f ∉ P`, then `M_f` is projective over `R_f`: the sheaf attached to `M` is a
vector bundle on `D(f)`.

## Main results

* `LinearIndependent.nonempty_basis_away`: linearly independent elements of `M` whose span contains
  `r M` form a basis of `M_r`.
* `Module.Finite.exists_basis_localizedModule_away`: spreading out of a finite basis of `S⁻¹M`.
* `Module.Projective.of_localizationSpan`: finite projectivity is local for the Zariski topology.
* `Module.projective_localizedModule_away_of_mem_radical_span`: if `D(f)` is covered by opens `D(g)`
  with `M_g` finite projective, then `M_f` is projective.
* `Module.mem_freeLocus_of_projective_away`: if `M_f` is finite projective, then `M_P` is free for
  all `P ∈ D(f)`.
* `Module.Finite.projective_localizedModule_away_iff`: over a domain, `M_f` is projective if and
  only if `M_P` is free for all `P ∈ D(f)`.

## References

* The Stacks Project, Tag 00NX, for the comparison of these conditions, which over a general ring
  needs the ranks to be locally constant.
-/

public section

open Module TensorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If the span of a linearly independent family `v` in `M` contains `r M`, then the images of `v`
form a basis of `M_r` over `R_r`. -/
theorem LinearIndependent.nonempty_basis_away {I : Type*} {v : I → M} (hv : LinearIndependent R v)
    {r : R} (hr : ∀ x : M, r • x ∈ Submodule.span R (Set.range v)) :
    Nonempty (Basis I (Localization.Away r) (LocalizedModule.Away r M)) := by
  let φ := LocalizedModule.mkLinearMap (.powers r) M
  refine ⟨Basis.mk (hv.of_isLocalizedModule _ (.powers r) φ) fun x _ ↦ ?_⟩
  set T := Submodule.span (Localization.Away r) (Set.range (φ ∘ v))
  obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (.powers r) φ x
  have hle : Submodule.span R (Set.range v) ≤ (T.restrictScalars R).comap φ :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩)
  have hu : IsUnit (algebraMap R (Localization.Away r) (r * s)) := by
    rw [map_mul]
    exact (IsLocalization.Away.algebraMap_isUnit r).mul
      (IsLocalization.map_units (Localization.Away r) s)
  refine (Submodule.smul_mem_iff_of_isUnit T hu).mp ?_
  have : (r * (s : R)) • IsLocalizedModule.mk' φ m s = φ (r • m) := by
    rw [mul_smul, ← Submonoid.smul_def, IsLocalizedModule.mk'_cancel', map_smul]
  rw [algebraMap_smul, Function.uncurry_apply_pair, this]
  exact hle (hr m)

/-- If `R → S⁻¹R` is injective and `S⁻¹M` has a finite basis, then `M` contains a linearly
independent family indexed by the same type, whose span contains a multiple by an element of `S` of
every given element of `M`. -/
private theorem exists_linearIndependent_forall_exists_smul_mem_span {M' : Type*} [AddCommGroup M']
    [Module R M'] (S : Submonoid R) (f : M →ₗ[R] M') [IsLocalizedModule S f] (Rₛ : Type*)
    [CommRing Rₛ] [Algebra R Rₛ] [Module Rₛ M'] [IsScalarTower R Rₛ M'] [IsLocalization S Rₛ]
    [FaithfulSMul R Rₛ] {I : Type*} [Finite I] (b : Basis I Rₛ M') :
    ∃ v : I → M, LinearIndependent R v ∧
      ∀ x : M, ∃ t : S, t • x ∈ Submodule.span R (Set.range v) := by
  have := Fintype.ofFinite I
  -- Rescale the basis so that it comes from `M`.
  choose m hm using fun i ↦ IsLocalizedModule.surj S f (b i)
  let v : I → M := fun i ↦ (m i).1
  let b' : Basis I Rₛ M' := b.isUnitSMul (w := fun i ↦ algebraMap R Rₛ (m i).2)
    fun i ↦ IsLocalization.map_units Rₛ (m i).2
  have hb' (i : I) : f (v i) = b' i := by
    rw [Basis.isUnitSMul_apply, algebraMap_smul]
    exact (hm i).symm
  refine ⟨v, .of_comp f ?_, fun x ↦ ?_⟩
  · rw [show f ∘ v = b' from funext hb']
    exact b'.linearIndependent.restrict_scalars' R
  -- Clear the denominators of the coordinates of `f x`, and lift the resulting identity to `M`.
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite S (b'.repr (f x))
  choose c hc using hs
  have : f (s • x) = f (∑ i, c i • v i) := by
    rw [LinearMap.map_smul_of_tower, map_sum]
    conv_lhs => rw [← b'.sum_repr (f x), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hb', ← algebraMap_smul Rₛ (c i), hc, smul_assoc, Submonoid.smul_def]
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists S f).mp this
  refine ⟨t * s, ?_⟩
  rw [mul_smul, ht]
  exact Submodule.smul_mem _ (t : R) (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- **Spreading out a basis of a finitely generated module.** Let `R → S⁻¹R` be injective, and let
`M` be a finitely generated `R`-module such that `S⁻¹M` has a finite basis. Then `M_r` has a basis
indexed by the same type for some `r ∈ S`. For a finitely presented module, injectivity is not
needed (`Module.FinitePresentation.exists_basis_localizedModule_powers`). -/
theorem Module.Finite.exists_basis_localizedModule_away {M' : Type*} [AddCommGroup M']
    [Module R M'] (S : Submonoid R) (f : M →ₗ[R] M') [IsLocalizedModule S f] (Rₛ : Type*)
    [CommRing Rₛ] [Algebra R Rₛ] [Module Rₛ M'] [IsScalarTower R Rₛ M'] [IsLocalization S Rₛ]
    [FaithfulSMul R Rₛ] [Module.Finite R M] {I : Type*} [Finite I] (b : Basis I Rₛ M') :
    ∃ r ∈ S, Nonempty (Basis I (Localization.Away r) (LocalizedModule.Away r M)) := by
  obtain ⟨v, hv, hspan⟩ := exists_linearIndependent_forall_exists_smul_mem_span S f Rₛ b
  let Q := M ⧸ Submodule.span R (Set.range v)
  -- The finitely generated module `Q` vanishes after localization, so one element of `S` kills it.
  have : Subsingleton (LocalizedModule S Q) := by
    refine LocalizedModule.subsingleton_iff.mpr fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨t, ht⟩ := hspan x
    exact ⟨t, t.property, (Submodule.Quotient.mk_eq_zero _).mpr ht⟩
  obtain ⟨r, hr⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S
    (LocalizedModule.mkLinearMap S Q) LinearMap.id (0 : Q →ₗ[R] Q) (Subsingleton.elim _ _)
  refine ⟨r, r.property, hv.nonempty_basis_away fun x ↦ (Submodule.Quotient.mk_eq_zero _).mp ?_⟩
  simpa [Submonoid.smul_def] using LinearMap.congr_fun hr (Submodule.Quotient.mk x)

/-- **Finite projectivity is Zariski-local.** If `M_g` is a finite projective `R_g`-module for all
`g` in a set generating the unit ideal, then `M` is projective. -/
theorem Module.Projective.of_localizationSpan (s : Set R) (hs : Ideal.span s = ⊤)
    (hfin : ∀ g : s, Module.Finite (Localization.Away g.val) (LocalizedModule.Away g.val M))
    (hproj : ∀ g : s,
      Module.Projective (Localization.Away g.val) (LocalizedModule.Away g.val M)) :
    Module.Projective R M := by
  have : Module.FinitePresentation R M := .of_localizationSpan s hs fun g ↦
    Module.finitePresentation_of_projective _ _
  refine Module.freeLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
  obtain ⟨g, hg, hgx⟩ : ∃ g ∈ s, g ∉ x.asIdeal := by
    by_contra! h
    exact x.isPrime.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr h))
  exact Module.basicOpen_subset_freeLocus_iff.mpr (hproj ⟨g, hg⟩) hgx

/-- If `D(f)` is covered by basic opens `D(g)` for which `M_g` is a finite projective `R_g`-module,
then `M_f` is a projective `R_f`-module. The covering condition is that some power of `f` lies in
the ideal generated by the `g`. -/
theorem Module.projective_localizedModule_away_of_mem_radical_span (s : Set R) {f : R}
    (hf : f ∈ (Ideal.span s).radical)
    (hfin : ∀ g ∈ s, Module.Finite (Localization.Away g) (LocalizedModule.Away g M))
    (hproj : ∀ g ∈ s, Module.Projective (Localization.Away g) (LocalizedModule.Away g M)) :
    Module.Projective (Localization.Away f) (LocalizedModule.Away f M) := by
  let B := Localization.Away f
  -- For `g ∈ s`, the localization of `M_f` at `g` is a base change of `M_g`.
  have key (g : algebraMap R B '' s) :
      Module.Finite (Localization.Away g.val) (LocalizedModule.Away g.val (B ⊗[R] M)) ∧
      Module.Projective (Localization.Away g.val) (LocalizedModule.Away g.val (B ⊗[R] M)) := by
    obtain ⟨_, g, hg, rfl⟩ := g
    let C := Localization.Away (algebraMap R B g)
    have hu : IsUnit (algebraMap R C g) := by
      rw [IsScalarTower.algebraMap_apply R B C]
      exact IsLocalization.Away.algebraMap_isUnit _
    let A := Localization.Away g
    let : Algebra A C := (IsLocalization.Away.lift g hu).toAlgebra
    have : IsScalarTower R A C := .of_algebraMap_eq' (IsLocalization.Away.lift_comp g hu).symm
    let e : C ⊗[A] LocalizedModule.Away g M ≃ₗ[C]
        LocalizedModule.Away (algebraMap R B g) (B ⊗[R] M) :=
      AlgebraTensorModule.congr (.refl C C) (LocalizedModule.equivTensorProduct (.powers g) M) ≪≫ₗ
        AlgebraTensorModule.cancelBaseChange R A C C M ≪≫ₗ
        (AlgebraTensorModule.cancelBaseChange R B C C M).symm ≪≫ₗ
        (LocalizedModule.equivTensorProduct (.powers (algebraMap R B g)) (B ⊗[R] M)).symm
    have := hfin g hg
    have := hproj g hg
    exact ⟨.equiv e, .of_equiv e⟩
  have hs : Ideal.span (algebraMap R B '' s) = ⊤ := by
    obtain ⟨n, hn⟩ := hf
    rw [← Ideal.map_span]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hn)
      (by rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit f).pow n)
  have := Module.Projective.of_localizationSpan _ hs (fun g ↦ (key g).1) (fun g ↦ (key g).2)
  exact .of_equiv (LocalizedModule.equivTensorProduct (.powers f) M).symm

/-- If `M_f` is a finite projective `R_f`-module, then `M_P` is free for every prime `P` with
`f ∉ P`. No finiteness of `M` itself is needed. -/
theorem Module.mem_freeLocus_of_projective_away {f : R}
    [Module.Finite (Localization.Away f) (LocalizedModule.Away f M)]
    [Module.Projective (Localization.Away f) (LocalizedModule.Away f M)] {x : PrimeSpectrum R}
    (hx : f ∉ x.asIdeal) : x ∈ Module.freeLocus R M := by
  obtain ⟨y, rfl⟩ : x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away f))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ f]
    exact hx
  have hy : y ∈ Module.freeLocus (Localization.Away f) (LocalizedModule.Away f M) :=
    Module.freeLocus_eq_univ (R := Localization.Away f) (M := LocalizedModule.Away f M) ▸
      Set.mem_univ y
  rwa [Module.freeLocus_localization] at hy

/-- **Vector bundles on a basic open of the spectrum of a domain.** Let `M` be a finitely generated
module over a domain `R`, not assumed to be finitely presented. Then `M_f` is a projective
`R_f`-module if and only if `M_P` is free for every prime `P` with `f ∉ P`. -/
theorem Module.Finite.projective_localizedModule_away_iff [IsDomain R] [Module.Finite R M] {f : R} :
    Module.Projective (Localization.Away f) (LocalizedModule.Away f M) ↔
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ⊆ Module.freeLocus R M := by
  refine ⟨fun _ _ hx ↦ Module.mem_freeLocus_of_projective_away hx, fun h ↦ ?_⟩
  refine Module.projective_localizedModule_away_of_mem_radical_span
    {r | Module.Projective (Localization.Away r) (LocalizedModule.Away r M)} ?_
    (fun _ _ ↦ inferInstance) (fun _ ↦ id)
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  by_contra hfP
  have := hP.2
  have : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
    h (a := ⟨P, hP.2⟩) hfP
  have : FaithfulSMul R (Localization.AtPrime P) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)
  obtain ⟨r, hr, ⟨b⟩⟩ := Module.Finite.exists_basis_localizedModule_away P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl M) (Localization.AtPrime P)
    (Module.Free.chooseBasis (Localization.AtPrime P) (LocalizedModule P.primeCompl M))
  have : Module.Free (Localization.Away r) (LocalizedModule.Away r M) := .of_basis b
  exact hr (hP.1 (Ideal.subset_span (inferInstance :
    Module.Projective (Localization.Away r) (LocalizedModule.Away r M))))

end
