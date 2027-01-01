/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic
public import TauCeti.RingTheory.Valuation.PeriodTruncation
import TauCeti.Algebra.CharP.LinearMaps

/-!
# Fontaine's truncated valuation ring as a filtered Frobenius module

Let `E` be a field with a valuation `v`, let `p` be a prime with `0 < v p < 1`, and let `r` be a
natural number with `r < p - 1`. Fontaine's truncation `A = Valuation.PeriodTruncation v p r` of
the integers of `v` carries the filtration `Filⁱ A = Valuation.periodFiltration v p r i` and the
divided Frobenius maps `φᵢ [x] = [x ^ p / (-p) ^ i]` (`Valuation.periodFrobenius`).

Let `Λ` be a commutative ring with a Frobenius lift `σ` acting on the integers of `v`, such as
`W(k)` with its Witt-vector Frobenius when `E` is an algebraic extension of `K = Frac W(k)`. This
file makes `A` an object of the category `TauCeti.FilteredFrobeniusModule σ p` of filtered
Frobenius modules over `(Λ, σ, p)`, in which Fontaine–Laffaille modules live: the filtration is
`Filⁱ A` for `i ≥ 0` and all of `A` for `i ≤ 0`, the divided Frobenius map in degree `i ≥ 0` is
`φᵢ`, and in negative degrees it is zero, as it must be in a ring killed by `p`. The relation
`φᵢ = p • φᵢ₊₁` on `Filⁱ⁺¹ A` holds because both sides vanish. A field map `E → E'` along which
the valuations are equivalent and which is compatible with the actions of `Λ` induces a morphism
of these objects, functorially.

Morphisms from a Fontaine–Laffaille module `M` killed by `p` into this object form Fontaine's
group of period solutions `J(M, E)`; over an algebraic closure of `K` it is the torsion
crystalline representation attached to `M`, and counting it over smaller fields bounds the
ramification of the splitting field of that representation.

The underlying module need not have finite length, so the object lies in the ambient category
`TauCeti.FilteredFrobeniusModule σ p` rather than in Fontaine and Laffaille's torsion
subcategory.

## Main definitions

* `Valuation.PeriodTruncation.filteredFrobeniusModule`: the truncation `A` as a filtered
  Frobenius module over `(Λ, σ, p)`.
* `Valuation.PeriodTruncation.instModuleZModHom`: morphisms into the truncation form an
  `𝔽ₚ`-vector space.
* `Valuation.PeriodTruncation.filteredFrobeniusModuleMapOfAlgHom`: a `Λ`-algebra map of truncations
  compatible with the filtrations and the divided Frobenius maps, as a morphism of filtered
  Frobenius modules.
* `Valuation.PeriodTruncation.filteredFrobeniusModuleMap`: the `Λ`-algebra map of truncations
  `Valuation.PeriodTruncation.mapAlgHom` induced by a field map compatible with the valuations
  and the actions of `Λ`, as a morphism of filtered Frobenius modules.

## Main results

* `Valuation.PeriodTruncation.filteredFrobeniusModule_phi_natCast`,
  `Valuation.PeriodTruncation.filteredFrobeniusModule_phi_of_neg`: the divided Frobenius maps of
  the object are `φᵢ` in degree `i ≥ 0` and zero in negative degrees.
* `Valuation.PeriodTruncation.isSupportedIn_filteredFrobeniusModule`: the filtration is
  supported in `[0, r]`.
* `Valuation.PeriodTruncation.filteredFrobeniusModuleMap_id`,
  `Valuation.PeriodTruncation.filteredFrobeniusModuleMap_comp`: the induced morphisms are
  functorial.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), 43–56; §3.2.
* J.-M. Fontaine and G. Laffaille, *Construction de représentations p-adiques*, Ann. Sci. École
  Norm. Sup. (4) 15 (1982), §0.4.
-/

public section

open CategoryTheory TauCeti

universe u

namespace Valuation

variable {E : Type u} {Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation E Γ₀} {p r : ℕ} [Fact p.Prime] {Λ : Type*} [CommRing Λ] [Algebra Λ v.integer]
  {σ : Λ →+* Λ}

namespace PeriodTruncation

variable (v p r) in
/-- **Fontaine's truncated valuation ring as a filtered Frobenius module** over `(Λ, σ, p)`: the
truncation `A = Valuation.PeriodTruncation v p r` with `Filⁱ A = Valuation.periodFiltration v p r i`
for `i ≥ 0` and `Filⁱ A = A` for `i ≤ 0`, and with divided Frobenius maps `φᵢ` in degrees
`i ≥ 0` and zero in negative degrees. The ring `Λ`, such as `W(k)`, acts through the integers of
`v`, and `σ` is a Frobenius lift on `Λ`. -/
@[expose] noncomputable def filteredFrobeniusModule (hσ : DeltaRing.IsFrobeniusLift p σ)
    (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p) :
    FilteredFrobeniusModule σ (p : Λ) where
  toModuleCat := ModuleCat.of Λ (v.PeriodTruncation p r)
  fil i := (v.periodFiltration p r i.toNat).restrictScalars Λ
  fil_antitone _ _ hab :=
    Submodule.restrictScalars_mono _ (periodFiltration_antitone (Int.toNat_le_toNat hab))
  iSup_fil := top_le_iff.1 (le_iSup_of_le 0 (by simp))
  iInf_fil := le_bot_iff.1 (iInf_le_of_le ((r + 1 : ℕ) : ℤ)
    (by simp [periodFiltration_eq_bot hp0 hp1 hr (Nat.lt_succ_self r)]))
  phi i := if 0 ≤ i then v.periodFrobeniusSemilinearMap p r hσ hp0 hp1 hr i.toNat else 0
  phi_succ i x hx := by
    have : CharP (v.PeriodTruncation p r) p := charP_periodTruncation hp0 hp1 hr
    rw [Algebra.smul_def, map_natCast, CharP.cast_eq_zero, zero_mul]
    split_ifs with hi
    · rw [periodFrobeniusSemilinearMap_apply]
      exact periodFrobenius_eq_zero_of_mem_succ hp0 hp1 hr _
        (by rwa [show (i + 1).toNat = i.toNat + 1 by omega] at hx)
    · exact LinearMap.zero_apply _

variable (hσ : DeltaRing.IsFrobeniusLift p σ) (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
  (hr : r + 1 < p)

/-- The filtration step of the object in degree `i` is `Filⁱ A` for `i ≥ 0`, read through
`Int.toNat`, so it is `Fil⁰ A = A` for `i ≤ 0`. -/
theorem filteredFrobeniusModule_fil (i : ℤ) :
    (filteredFrobeniusModule v p r hσ hp0 hp1 hr).fil i =
      (v.periodFiltration p r i.toNat).restrictScalars Λ :=
  (rfl)

/-- Membership in the filtration step of the object in degree `i`. -/
theorem mem_filteredFrobeniusModule_fil {i : ℤ} {x : v.PeriodTruncation p r} :
    x ∈ (filteredFrobeniusModule v p r hσ hp0 hp1 hr).fil i ↔
      x ∈ v.periodFiltration p r i.toNat :=
  Iff.rfl

/-- In degree `i ≥ 0`, the filtration step of the object is `Filⁱ A`. -/
@[simp]
theorem filteredFrobeniusModule_fil_natCast (i : ℕ) :
    (filteredFrobeniusModule v p r hσ hp0 hp1 hr).fil i =
      (v.periodFiltration p r i).restrictScalars Λ := by
  rw [filteredFrobeniusModule_fil, Int.toNat_natCast]

/-- In degree `i ≤ 0`, the filtration step of the object is all of `A`. -/
theorem filteredFrobeniusModule_fil_of_nonpos {i : ℤ} (hi : i ≤ 0) :
    (filteredFrobeniusModule v p r hσ hp0 hp1 hr).fil i = ⊤ := by
  rw [filteredFrobeniusModule_fil, Int.toNat_of_nonpos hi, periodFiltration_zero,
    Submodule.restrictScalars_top]
  -- The two tops differ only in the instance path to the module structure of the carrier.
  rfl

/-- The divided Frobenius map of the object in degree `i` is `φᵢ` for `i ≥ 0`, read through
`Int.toNat`, and zero for `i < 0`. -/
theorem filteredFrobeniusModule_phi (i : ℤ)
    (x : (filteredFrobeniusModule v p r hσ hp0 hp1 hr).fil i) :
    (filteredFrobeniusModule v p r hσ hp0 hp1 hr).phi i x =
      (if 0 ≤ i then v.periodFrobenius p r i.toNat ⟨x.val, x.property⟩ else 0 :
        filteredFrobeniusModule v p r hσ hp0 hp1 hr) := by
  by_cases hi : 0 ≤ i
  · simp only [filteredFrobeniusModule, hi, ↓reduceIte]
    exact periodFrobeniusSemilinearMap_apply hσ hp0 hp1 hr i.toNat x
  · simp only [filteredFrobeniusModule, hi, ↓reduceIte]
    exact LinearMap.zero_apply x

/-- In degree `i ≥ 0`, the divided Frobenius map of the object is `φᵢ [x] = [x ^ p / (-p) ^ i]`. -/
@[simp]
theorem filteredFrobeniusModule_phi_natCast (i : ℕ) (x : v.PeriodTruncation p r)
    (hx : x ∈ v.periodFiltration p r i) :
    (filteredFrobeniusModule v p r hσ hp0 hp1 hr).phi i
        ⟨x, by rw [filteredFrobeniusModule_fil_natCast]; exact hx⟩ =
      v.periodFrobenius p r i ⟨x, hx⟩ := by
  simp only [filteredFrobeniusModule_phi, Nat.cast_nonneg, ↓reduceIte]
  -- The degree `(i : ℤ).toNat` is only propositionally equal to `i`.
  have key : ∀ j (h : j = i) (hj : x ∈ v.periodFiltration p r j),
      v.periodFrobenius p r j ⟨x, hj⟩ = v.periodFrobenius p r i ⟨x, h ▸ hj⟩ := by
    rintro _ rfl _
    rfl
  exact key _ (Int.toNat_natCast i) _

/-- In negative degrees, the divided Frobenius maps of the object vanish. -/
theorem filteredFrobeniusModule_phi_of_neg {i : ℤ} (hi : i < 0)
    (x : (filteredFrobeniusModule v p r hσ hp0 hp1 hr).fil i) :
    (filteredFrobeniusModule v p r hσ hp0 hp1 hr).phi i x = 0 := by
  simp [filteredFrobeniusModule_phi, not_le.2 hi]

/-- The filtration of the truncation is supported in `[0, r]`. -/
theorem isSupportedIn_filteredFrobeniusModule :
    (filteredFrobeniusModule v p r hσ hp0 hp1 hr).IsSupportedIn 0 r :=
  (FilteredFrobeniusModule.isSupportedIn_iff _ _ _).2
    ⟨filteredFrobeniusModule_fil_of_nonpos hσ hp0 hp1 hr le_rfl, by
      rw [filteredFrobeniusModule_fil, show ((r : ℤ) + 1).toNat = r + 1 by omega,
        periodFiltration_eq_bot hp0 hp1 hr (Nat.lt_succ_self r), Submodule.restrictScalars_bot]
      -- The two bottoms differ only in the instance path to the module structure of the carrier.
      rfl⟩

/-- Period morphisms form an `𝔽ₚ`-vector space because the truncation is killed by `p`,
regardless of the torsion exponent of the source. -/
noncomputable instance instModuleZModHom {M : FilteredFrobeniusModule.{u} σ (p : Λ)} :
    Module (ZMod p) (M ⟶ filteredFrobeniusModule v p r hσ hp0 hp1 hr) :=
  FilteredFrobeniusModule.homZModModule (by
    -- The bundled carrier has the quotient's natural scalar action definitionally.
    -- Work in the quotient to make its ring structure and characteristic available.
    change ∀ y : v.PeriodTruncation p r, p • y = 0
    have := charP_periodTruncation hp0 hp1 hr
    exact Module.nsmul_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero (v.PeriodTruncation p r) p))

/-! ### Functoriality -/

variable {E' E'' : Type u} {Γ₀' Γ₀'' : Type*} [Field E'] [Field E'']
  [LinearOrderedCommGroupWithZero Γ₀'] [LinearOrderedCommGroupWithZero Γ₀'']
  {v' : Valuation E' Γ₀'} {v'' : Valuation E'' Γ₀''}
  [Algebra Λ v'.integer] [Algebra Λ v''.integer]

variable (hp0' : (p : E') ≠ 0) (hp1' : v' (p : E') < 1)

/-- A `Λ`-algebra homomorphism `A(E) → A(E')` of truncations that respects the filtrations and
commutes with the divided Frobenius maps, as a morphism of filtered Frobenius modules. -/
noncomputable def filteredFrobeniusModuleMapOfAlgHom
    (f : v.PeriodTruncation p r →ₐ[Λ] v'.PeriodTruncation p r)
    (hfil : ∀ (i : ℕ), ∀ a ∈ v.periodFiltration p r i, f a ∈ v'.periodFiltration p r i)
    (hφ : ∀ (i : ℕ) (a : v.periodFiltration p r i),
      f (v.periodFrobenius p r i a) = v'.periodFrobenius p r i ⟨f a, hfil i a a.property⟩) :
    filteredFrobeniusModule v p r hσ hp0 hp1 hr ⟶
      filteredFrobeniusModule v' p r hσ hp0' hp1' hr where
  -- The `ModuleCat` carrier of the object is the truncation by definition. The goals below apply
  -- `f.toLinearMap` through the module structure of that carrier, which
  -- `AlgHom.toLinearMap_apply` does not match syntactically, so `change` restates them for `f`.
  hom := f.toLinearMap
  map_fil i x hx := by
    refine (mem_filteredFrobeniusModule_fil hσ hp0' hp1' hr).2 ?_
    change f x ∈ _
    exact hfil i.toNat x ((mem_filteredFrobeniusModule_fil hσ hp0 hp1 hr).1 hx)
  hom_phi i x hx := by
    by_cases hi : 0 ≤ i
    · simp only [filteredFrobeniusModule_phi, hi, ↓reduceIte]
      change f (v.periodFrobenius p r i.toNat ⟨x, hx⟩) =
        v'.periodFrobenius p r i.toNat ⟨f x, hfil i.toNat x hx⟩
      exact hφ i.toNat ⟨x, hx⟩
    · rw [filteredFrobeniusModule_phi_of_neg _ _ _ _ (not_le.1 hi),
        filteredFrobeniusModule_phi_of_neg _ _ _ _ (not_le.1 hi)]
      change f 0 = 0
      exact map_zero f

/-- The underlying map of the morphism attached to an algebra homomorphism is that
homomorphism. -/
@[simp]
theorem filteredFrobeniusModuleMapOfAlgHom_hom_apply
    (f : v.PeriodTruncation p r →ₐ[Λ] v'.PeriodTruncation p r)
    (hfil : ∀ (i : ℕ), ∀ a ∈ v.periodFiltration p r i, f a ∈ v'.periodFiltration p r i)
    (hφ : ∀ (i : ℕ) (a : v.periodFiltration p r i),
      f (v.periodFrobenius p r i a) = v'.periodFrobenius p r i ⟨f a, hfil i a a.property⟩)
    (x : filteredFrobeniusModule v p r hσ hp0 hp1 hr) :
    (filteredFrobeniusModuleMapOfAlgHom hσ hp0 hp1 hr hp0' hp1' f hfil hφ).hom x = f x :=
  (rfl)

/-- The morphism of filtered Frobenius modules `A(E) → A(E')` induced by a field map
`g : E → E'` along which the valuations are equivalent and which is compatible with the actions
of `Λ` on the integers; for instance a `K`-embedding of algebraic extensions of
`K = Frac W(k)`, with `Λ = W(k)`. -/
noncomputable def filteredFrobeniusModuleMap (g : E →+* E') (hg : (v'.comap g).IsEquiv v)
    (hgΛ : ∀ c : Λ, g (algebraMap Λ v.integer c) = algebraMap Λ v'.integer c) :
    filteredFrobeniusModule v p r hσ hp0 hp1 hr ⟶
      filteredFrobeniusModule v' p r hσ hp0' hp1' hr :=
  filteredFrobeniusModuleMapOfAlgHom hσ hp0 hp1 hr hp0' hp1' (mapAlgHom p r g hg hgΛ)
    (fun i _ ha => by simpa using periodFiltration_le_comap_map hg i ha)
    fun i a => by simpa using map_periodFrobenius hp0 hp1 hr hg a

@[simp]
theorem filteredFrobeniusModuleMap_hom_apply (g : E →+* E') (hg : (v'.comap g).IsEquiv v)
    (hgΛ : ∀ c : Λ, g (algebraMap Λ v.integer c) = algebraMap Λ v'.integer c)
    (x : filteredFrobeniusModule v p r hσ hp0 hp1 hr) :
    (filteredFrobeniusModuleMap hσ hp0 hp1 hr hp0' hp1' g hg hgΛ).hom x = map p r g hg x :=
  congrFun (coe_mapAlgHom hg hgΛ) x

/-- The identity of `E` induces the identity morphism of the truncation. -/
@[simp]
theorem filteredFrobeniusModuleMap_id (hg : (v.comap (RingHom.id E)).IsEquiv v)
    (hgΛ : ∀ c : Λ, RingHom.id E (algebraMap Λ v.integer c) = algebraMap Λ v.integer c) :
    filteredFrobeniusModuleMap hσ hp0 hp1 hr hp0 hp1 (RingHom.id E) hg hgΛ = 𝟙 _ := by
  refine FilteredFrobeniusModule.hom_ext (LinearMap.ext fun x => ?_)
  rw [filteredFrobeniusModuleMap_hom_apply, FilteredFrobeniusModule.hom_id, LinearMap.id_apply]
  exact RingHom.congr_fun (map_id hg) x

/-- The morphism induced by a composite of field maps is the composite of the induced
morphisms. -/
theorem filteredFrobeniusModuleMap_comp (hp0'' : (p : E'') ≠ 0) (hp1'' : v'' (p : E'') < 1)
    {g : E →+* E'} {g' : E' →+* E''} (hg : (v'.comap g).IsEquiv v)
    (hg' : (v''.comap g').IsEquiv v') (hgg' : (v''.comap (g'.comp g)).IsEquiv v)
    (hgΛ : ∀ c : Λ, g (algebraMap Λ v.integer c) = algebraMap Λ v'.integer c)
    (hgΛ' : ∀ c : Λ, g' (algebraMap Λ v'.integer c) = algebraMap Λ v''.integer c)
    (hgg'Λ : ∀ c : Λ, g'.comp g (algebraMap Λ v.integer c) = algebraMap Λ v''.integer c) :
    filteredFrobeniusModuleMap hσ hp0 hp1 hr hp0'' hp1'' (g'.comp g) hgg' hgg'Λ =
      filteredFrobeniusModuleMap hσ hp0 hp1 hr hp0' hp1' g hg hgΛ ≫
        filteredFrobeniusModuleMap hσ hp0' hp1' hr hp0'' hp1'' g' hg' hgΛ' := by
  refine FilteredFrobeniusModule.hom_ext (LinearMap.ext fun x => ?_)
  rw [FilteredFrobeniusModule.hom_comp, LinearMap.comp_apply, filteredFrobeniusModuleMap_hom_apply,
    filteredFrobeniusModuleMap_hom_apply, filteredFrobeniusModuleMap_hom_apply]
  exact RingHom.congr_fun (map_comp hg hg' hgg') x

end PeriodTruncation

end Valuation
