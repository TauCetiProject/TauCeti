/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.PeriodicSequences.Hom
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Units
public import TauCeti.RingTheory.Perfectoid.PadicTest.NearZeros

/-!
# Root systems of units of a `p`-adic test and periodic sequences over its tilt

Let `c` be a `p`-adic test over an integral perfectoid ring `R` and let `ω` be a character of
`(ℚ≥0, +)` in `R` whose value at `a` is a root of unity of order the denominator of `a` (in the
motivating case `R = O_C`, `ω a = (ε ^ a)♯` for a compatible system `ε` of roots of unity in the
tilt). A unit `v` of the ring of `c` has a root system `r`, a character of `ℚ≥0` with `r 1 = v`,
and the sequences `k ↦ ω n ^ k * r n` lift along the untilt to periodic sequences `x n` over the
tilt of `c` (`TauCeti.PadicTest.exists_rootSystem_periodicSequences`).

An algebra map `φ` from the periodic sequences over the tilt of `c` to the tilt of a test `d`
gives a map of tests `TauCeti.PadicTest.baseOfHom φ : c ⟶ d`, whose tilt is `φ` on constant
sequences, and a character `TauCeti.PadicTest.rootSystemOfHom ω hx φ : n ↦ (φ (x n))♯` in the
ring of `d`. When `ω 1` maps to `1` in the ring of `d`, this character is a root system of the
image of `v`. For tests `d` in whose cells the `ω a` stay primitive roots of unity,
`φ ↦ (rootSystemOfHom φ, baseOfHom φ)` is a bijection onto the pairs of a map of tests
`f : c ⟶ d` and a root system of `f v` (`TauCeti.PadicTest.rootSystemEquiv`). Both components are
natural in `d`, and the shift of periodic sequences multiplies the root system by `ω` and keeps
the map of tests (`TauCeti.PadicTest.rootSystemOfHom_comp_shift`,
`TauCeti.PadicTest.baseOfHom_comp_shift`). The motivation is the toric tower of Faltings and
Scholze, the tower of compatible roots of a unit.

## Main definitions

* `TauCeti.PadicTest.baseOfHom`: the map of tests underlying an algebra map from periodic
  sequences over the tilt of `c` to the tilt of `d`.
* `TauCeti.PadicTest.rootSystemOfHom`: the root system `n ↦ (φ (x n))♯` it induces.
* `TauCeti.PadicTest.rootSystemEquiv`: the bijection `φ ↦ (rootSystemOfHom φ, baseOfHom φ)`.

## Main results

* `TauCeti.PadicTest.existsUnique_baseOfHom_eq_and_untilt_eq`: for a map of tests `f : c ⟶ d` and
  a root system `u` of `f (r 1)`, exactly one `φ` has `baseOfHom φ = f` and `(φ (x n))♯ = u n`.
* `TauCeti.PadicTest.exists_rootSystem_periodicSequences`: root systems of units and their
  periodic lifts exist.
* `TauCeti.PadicTest.baseOfHom_comp`, `TauCeti.PadicTest.rootSystemOfHom_comp`: naturality in `d`.
* `TauCeti.PadicTest.tilt_map_baseOfHom`: the tilt of `baseOfHom φ` is `φ` on constants.
* `TauCeti.PadicTest.rootSystemOfHom_ofAdd_one`: the value at `1`.
* `TauCeti.PadicTest.untilt_map_shift`, `TauCeti.PadicTest.rootSystemOfHom_comp_shift`,
  `TauCeti.PadicTest.baseOfHom_comp_shift`: precomposing with the shift multiplies the root system
  by `ω` and does not change the map of tests.

## References

* G. Faltings, *p-adic Hodge theory*, J. Amer. Math. Soc. 1 (1988); P. Scholze, *p-adic Hodge
  theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), Lemma 4.5: the perfectoid toric
  tower of compatible roots of a unit.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.KummerTorsor.PadicTest.baseOfHom`,
  `untilt_map_eq_mul_of_forall`, `existsUnique_cell_hom_untilt_eq`,
  `existsUnique_baseOfHom_eq_and_untilt_eq`, `exists_rootSystem_periodicSeq`,
  `rootSystemOfHom`, `compatibleRootsIso` and the shift step of `isLine_compatibleRoots`). There
  the base is `O_C` and `ω a = (ε ^ a)♯`; here the base is any integral perfectoid ring and `ω`
  any character with the root-of-unity hypotheses, and the bijection is stated for each test.
-/

public section

universe u

open CategoryTheory Multiplicative

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]

/-- The ring of periodic sequences over the tilt of a test, as an algebra over the tilt of the
base. -/
local notation "Per " c:max => periodicSequences (PreTilt R p) (PreTilt (ProdRing c) p)

section Base

variable [Perfectoid.IsIntegralPerfectoid p R] {c d e : PadicTest p R}

/-- The map of tests `c ⟶ d` whose tilt is the restriction of `φ` to constant sequences. -/
noncomputable def baseOfHom (φ : Per c →ₐ[PreTilt R p] d.TiltRing) : c ⟶ d :=
  (c.tiltAlgHomEquiv d).symm (φ.comp (periodicSequences.const (PreTilt R p) c.TiltRing))

/-- The tilt of `baseOfHom φ` is `φ` restricted to constant sequences. -/
theorem tilt_map_baseOfHom (φ : Per c →ₐ[PreTilt R p] d.TiltRing) :
    tilt.map (baseOfHom φ) =
      CommAlgCat.ofHom (φ.comp (periodicSequences.const (PreTilt R p) c.TiltRing)) := by
  rw [tilt_map, baseOfHom, tiltAlgHom_tiltAlgHomEquiv_symm_apply]

/-- The tilt of `baseOfHom φ` is `φ` on constant sequences. The underlying ring map of
`baseOfHom φ` is written as a coercion, which is its `simp`-normal form. -/
@[simp]
theorem preTiltMap_baseOfHom_apply (φ : Per c →ₐ[PreTilt R p] d.TiltRing) (y : c.TiltRing) :
    PreTilt.map p (RingHomClass.toRingHom (F := c.ProdRing →ₐ[R] d.ProdRing) (baseOfHom φ)) y =
      φ (periodicSequences.const (PreTilt R p) c.TiltRing y) := by
  rw [← AlgHom.toRingHom_eq_coe, ← tiltAlgHom_apply, baseOfHom,
    tiltAlgHom_tiltAlgHomEquiv_symm_apply, AlgHom.comp_apply]

/-- `baseOfHom φ` is the map of tests whose tilt agrees with `φ` on constant sequences. -/
theorem baseOfHom_eq_of_forall {φ : Per c →ₐ[PreTilt R p] d.TiltRing} {f : c ⟶ d}
    (h : ∀ y : c.TiltRing,
      φ (periodicSequences.const (PreTilt R p) c.TiltRing y) = PreTilt.map p f.toRingHom y) :
    baseOfHom φ = f :=
  (Equiv.symm_apply_eq _).2 <| AlgHom.ext fun y ↦ by
    rw [tiltAlgHomEquiv_apply, tiltAlgHom_apply, AlgHom.comp_apply, h]

/-- Precomposing with the shift does not change `baseOfHom`: the shift fixes constant sequences. -/
@[simp]
theorem baseOfHom_comp_shift (φ : Per c →ₐ[PreTilt R p] d.TiltRing) :
    baseOfHom (φ.comp (periodicSequences.shift (PreTilt R p) c.TiltRing)) = baseOfHom φ :=
  baseOfHom_eq_of_forall fun y ↦ by
    rw [AlgHom.comp_apply, periodicSequences.shift_const, AlgHom.toRingHom_eq_coe,
      preTiltMap_baseOfHom_apply]

/-- `baseOfHom` is natural in the target test. -/
@[simp]
theorem baseOfHom_comp (φ : Per c →ₐ[PreTilt R p] d.TiltRing) (f : d ⟶ e) :
    baseOfHom ((d.tiltAlgHom f).comp φ) = baseOfHom φ ≫ f :=
  baseOfHom_eq_of_forall fun y ↦ by
    rw [AlgHom.comp_apply, tiltAlgHom_apply, ← preTiltMap_baseOfHom_apply]
    exact (RingHom.congr_fun (PreTilt.map_comp ..) y).symm

/-- A termwise relation between the untilts of two periodic sequences passes through `φ`: if the
images under `f = baseOfHom φ` satisfy `f (w k)♯ = t * f (w' k)♯` for every `k`, then
`(φ w)♯ = t * (φ w')♯`. -/
theorem untilt_map_eq_mul_of_forall (φ : Per c →ₐ[PreTilt R p] d.TiltRing) (t : d.ProdRing)
    (w w' : Per c) (hw : ∀ k : ℕ, (baseOfHom φ).toRingHom (w.val k).untilt =
      t * (baseOfHom φ).toRingHom (w'.val k).untilt) :
    (φ w).untilt = t * (φ w').untilt := by
  funext j
  let ev : d.ProdRing →+* d.Cell j := Pi.evalRingHom d.Cell j
  obtain ⟨k, hk⟩ := periodicSequences.exists_eq_eval ((PreTilt.map p ev).comp φ.toRingHom) ![w, w']
  have h_at (y : Per c) (hy : PreTilt.map p ev (φ y) =
      PreTilt.map p ev (φ (periodicSequences.const (PreTilt R p) c.TiltRing (y.val k)))) :
      (φ y).untilt j = (baseOfHom φ).toRingHom (y.val k).untilt j := by
    have h := congrArg PreTilt.untilt hy
    rwa [PreTilt.untilt_natural, PreTilt.untilt_natural, ← preTiltMap_baseOfHom_apply,
      PreTilt.untilt_natural] at h
  rw [Pi.mul_apply, h_at w (by simpa using hk 0), h_at w' (by simpa using hk 1), hw,
    Pi.mul_apply]

variable (ω : Multiplicative ℚ≥0 →* R)

omit [Perfectoid.IsIntegralPerfectoid p R] in
/-- The statement on one cell. Let `r` be a character of `ℚ≥0` in the ring of `c`, and let the
periodic sequences `x n` over the tilt of `c` have untilts `k ↦ ω n ^ k * r n`. Let `f : c ⟶ d` and
a character `u` in the ring of `d` satisfy `u 1 = f (r 1)`. In the cell `j` of `d`, let `f (r 1)`
be nonzero and let the `ω a` be primitive roots of unity of order the denominator of `a`. Then
exactly one ring map `ϕ` from the periodic sequences to the tilt of that cell restricts on
constants to the tilt of `f` followed by the projection and has `(ϕ (x n))♯ = u n j`. -/
private theorem existsUnique_cell (r : Multiplicative ℚ≥0 →* c.ProdRing)
    (x : Multiplicative ℚ≥0 → Per c)
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (f : c ⟶ d) (u : Multiplicative ℚ≥0 →* d.ProdRing)
    (hu : u (ofAdd 1) = f.toRingHom (r (ofAdd 1)))
    (j : d.Index) (hr : f.toRingHom (r (ofAdd 1)) j ≠ 0) (hω : ∀ a : Multiplicative ℚ≥0,
      IsPrimitiveRoot (d.structureMap (ω a) j) a.toAdd.den) :
    ∃! ϕ : Per c →+* PreTilt (d.Cell j) p,
      ϕ.comp (periodicSequences.const (PreTilt R p) c.TiltRing : c.TiltRing →+* Per c) =
          PreTilt.map p ((Pi.evalRingHom d.Cell j).comp f.toRingHom) ∧
        ∀ n : Multiplicative ℚ≥0, (ϕ (x n)).untilt = u n j := by
  let g : c.ProdRing →+* d.Cell j := (Pi.evalRingHom d.Cell j).comp f.toRingHom
  have hg (a : R) : g (c.structureMap a) = d.structureMap a j :=
    congrFun (RingHom.congr_fun (toRingHom_comp_structureMap f) a) j
  let ζ : Multiplicative ℚ≥0 →* d.Cell j := (Pi.evalMonoidHom d.Cell j).comp
    (d.structureMap.toMonoidHom.comp ω)
  have hx' (n : Multiplicative ℚ≥0) (k : ℕ) :
      PreTilt.untilt (PreTilt.map p g ((x n).val k)) = (ζ ^ k * g.toMonoidHom.comp r) n := by
    simp [PreTilt.untilt_natural, hx, ζ, hg]
  exact periodicSequences.existsUnique_ringHom (PreTilt.map p g) PreTilt.untilt ζ
    (g.toMonoidHom.comp r) ((Pi.evalMonoidHom d.Cell j).comp u) x hx' hr
    (fun a ↦ by simpa [ζ] using hω a) (congrFun hu j)

/-- Let `r` be a character of `ℚ≥0` in the ring of `c`, and let the periodic sequences `x n` over
the tilt of `c` have untilts `k ↦ ω n ^ k * r n`. Let `f : c ⟶ d` be a map of tests such that
`f (r 1)` is nonzero in every cell of `d`, as it is when `r 1` is a unit, and let `u` be a
character in the ring of `d` with `u 1 = f (r 1)`. If the `ω a` are primitive roots of unity of
order the denominator of `a` in every cell of `d`, then exactly one `φ` from the periodic
sequences to the tilt of `d` has `baseOfHom φ = f` and `(φ (x n))♯ = u n`. -/
theorem existsUnique_baseOfHom_eq_and_untilt_eq (r : Multiplicative ℚ≥0 →* c.ProdRing)
    (x : Multiplicative ℚ≥0 → Per c) (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (f : c ⟶ d) (u : Multiplicative ℚ≥0 →* d.ProdRing)
    (hu : u (ofAdd 1) = f.toRingHom (r (ofAdd 1)))
    (hr : ∀ j : d.Index, f.toRingHom (r (ofAdd 1)) j ≠ 0)
    (hω : ∀ (j : d.Index) (a : Multiplicative ℚ≥0),
      IsPrimitiveRoot (d.structureMap (ω a) j) a.toAdd.den) :
    ∃! φ : Per c →ₐ[PreTilt R p] d.TiltRing,
      baseOfHom φ = f ∧ ∀ n : Multiplicative ℚ≥0, (φ (x n)).untilt = u n := by
  choose ϕ hϕ h_unique using fun j ↦ existsUnique_cell ω r x hx f u hu j (hr j) (hω j)
  let ψ : Per c →+* d.TiltRing :=
    (PreTilt.piEquiv (A := d.Cell) p).symm.toRingHom.comp (RingHom.pi ϕ)
  have hψ_cell (j : d.Index) (y : Per c) :
      PreTilt.map p (Pi.evalRingHom d.Cell j) (ψ y) = ϕ j y := by
    have h := congrFun ((PreTilt.piEquiv (A := d.Cell) p).apply_symm_apply (RingHom.pi ϕ y)) j
    rwa [PreTilt.piEquiv_apply] at h
  have hψ_const (y : c.TiltRing) :
      ψ (periodicSequences.const (PreTilt R p) c.TiltRing y) = PreTilt.map p f.toRingHom y := by
    refine (PreTilt.piEquiv (A := d.Cell) p).injective (funext fun j ↦ ?_)
    rw [PreTilt.piEquiv_apply, PreTilt.piEquiv_apply, hψ_cell]
    exact (RingHom.congr_fun (hϕ j).1 y).trans (RingHom.congr_fun (PreTilt.map_comp ..) y)
  have hψ_comm (a : PreTilt R p) :
      ψ (algebraMap (PreTilt R p) (Per c) a) = algebraMap (PreTilt R p) d.TiltRing a := by
    rw [← (periodicSequences.const (PreTilt R p) c.TiltRing).commutes, hψ_const,
      ← tiltAlgHom_apply]
    exact (c.tiltAlgHom f).commutes a
  refine ⟨{ ψ with commutes' := hψ_comm },
    ⟨baseOfHom_eq_of_forall hψ_const, fun n ↦ funext fun j ↦ ?_⟩, ?_⟩
  · have h := (hϕ j).2 n
    rw [← hψ_cell, PreTilt.untilt_natural] at h
    exact h
  · rintro ψ' ⟨rfl, hψ'⟩
    have h_eq (j : d.Index) :
        (PreTilt.map p (Pi.evalRingHom d.Cell j)).comp ψ'.toRingHom = ϕ j := by
      refine h_unique j _ ⟨RingHom.ext fun y ↦ ?_, fun n ↦ ?_⟩
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← preTiltMap_baseOfHom_apply, PreTilt.map_comp, RingHom.comp_apply]
      · rw [RingHom.comp_apply, PreTilt.untilt_natural]
        exact congrFun (hψ' n) j
    refine AlgHom.ext fun y ↦ (PreTilt.piEquiv (A := d.Cell) p).injective (funext fun j ↦ ?_)
    rw [PreTilt.piEquiv_apply, PreTilt.piEquiv_apply]
    exact (RingHom.congr_fun (h_eq j) y).trans (hψ_cell j y).symm

omit [Perfectoid.IsIntegralPerfectoid p R] in
/-- Let `v` be a unit of the ring of `c`, and let `ω a ^ a.den = 1` in the ring of `c` for every
`a`. Then `v` has a root system `r` (a character of `ℚ≥0` with `r 1 = v`), and there are periodic
sequences `x n` over the tilt of `c` whose untilts are `k ↦ ω n ^ k * r n`. -/
theorem exists_rootSystem_periodicSequences {v : c.ProdRing} (hv : IsUnit v)
    (hω : ∀ a : Multiplicative ℚ≥0, c.structureMap (ω a) ^ a.toAdd.den = 1) :
    ∃ (r : Multiplicative ℚ≥0 →* c.ProdRing) (x : Multiplicative ℚ≥0 → Per c),
      r (ofAdd 1) = v ∧ ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
        ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n := by
  choose σ hσ using PreTilt.untilt_surjective (A := c.ProdRing) (p := p)
    fun a ↦ TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos
  obtain ⟨s, hs⟩ := TauCeti.exists_monoidHom_rat_apply_ofAdd_one hv.unit
  let r : Multiplicative ℚ≥0 →* c.ProdRing :=
    (Units.coeHom _).comp (s.comp (AddMonoidHom.toMultiplicative NNRat.coeHom.toAddMonoidHom))
  have hper (n : Multiplicative ℚ≥0) :
      Function.Periodic (fun k ↦ σ (c.structureMap (ω n) ^ k * r n)) n.toAdd.den := fun k ↦ by
    simp [pow_add, hω]
  refine ⟨r, fun n ↦ ⟨fun k ↦ σ (c.structureMap (ω n) ^ k * r n),
    mem_periodicSequences_iff.mpr ⟨_, n.toAdd.den_pos, hper n⟩⟩, ?_, fun n k ↦ hσ _⟩
  simp [r, hs]

/-- Given periodic sequences `x n` lifting `k ↦ ω n ^ k * r n`, an algebra map `φ` from the
periodic sequences over the tilt of `c` to the tilt of `d` induces the character
`n ↦ (φ (x n))♯` of `ℚ≥0` in the ring of `d`. -/
noncomputable def rootSystemOfHom {r : Multiplicative ℚ≥0 →* c.ProdRing}
    {x : Multiplicative ℚ≥0 → Per c}
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (φ : Per c →ₐ[PreTilt R p] d.TiltRing) : Multiplicative ℚ≥0 →* d.ProdRing where
  toFun n := (φ (x n)).untilt
  map_one' := by
    have h (k : ℕ) : (baseOfHom φ).toRingHom ((x 1).val k).untilt =
        1 * (baseOfHom φ).toRingHom ((1 : Per c).val k).untilt := by simp [hx]
    simpa using untilt_map_eq_mul_of_forall φ 1 (x 1) 1 h
  map_mul' a b := by
    have h (k : ℕ) : (baseOfHom φ).toRingHom ((x (a * b)).val k).untilt =
        1 * (baseOfHom φ).toRingHom ((x a * x b).val k).untilt := by
      rw [one_mul]
      congr 1
      rw [Subalgebra.coe_mul, Pi.mul_apply, map_mul, hx, hx, hx]
      simp only [map_mul, mul_pow]
      ring
    simpa using untilt_map_eq_mul_of_forall φ 1 (x (a * b)) (x a * x b) h

section RootSystemOfHom

variable {ω}

/-- The value of `rootSystemOfHom ω hx φ` at `n` is the untilt of `φ (x n)`. -/
@[simp]
theorem rootSystemOfHom_apply {r : Multiplicative ℚ≥0 →* c.ProdRing}
    {x : Multiplicative ℚ≥0 → Per c}
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (φ : Per c →ₐ[PreTilt R p] d.TiltRing) (n : Multiplicative ℚ≥0) :
    rootSystemOfHom ω hx φ n = (φ (x n)).untilt :=
  (rfl)

/-- If `ω 1` maps to `1` in the ring of `d`, the root system of `φ` is a root system of the image
of `r 1` under `baseOfHom φ`. -/
theorem rootSystemOfHom_ofAdd_one {r : Multiplicative ℚ≥0 →* c.ProdRing}
    {x : Multiplicative ℚ≥0 → Per c} (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (hω : d.structureMap (ω (ofAdd 1)) = 1) (φ : Per c →ₐ[PreTilt R p] d.TiltRing) :
    rootSystemOfHom ω hx φ (ofAdd 1) = (baseOfHom φ).toRingHom (r (ofAdd 1)) := by
  have h (k : ℕ) : (baseOfHom φ).toRingHom ((x (ofAdd 1)).val k).untilt =
      (baseOfHom φ).toRingHom (r (ofAdd 1)) *
        (baseOfHom φ).toRingHom ((1 : Per c).val k).untilt := by
    rw [hx, map_mul, map_pow, ← RingHom.comp_apply, toRingHom_comp_structureMap, hω]
    simp
  rw [rootSystemOfHom_apply]
  simpa using untilt_map_eq_mul_of_forall φ _ (x (ofAdd 1)) 1 h

/-- `rootSystemOfHom` is natural in the target test. -/
@[simp]
theorem rootSystemOfHom_comp {r : Multiplicative ℚ≥0 →* c.ProdRing}
    {x : Multiplicative ℚ≥0 → Per c} (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (φ : Per c →ₐ[PreTilt R p] d.TiltRing) (f : d ⟶ e) :
    rootSystemOfHom ω hx ((d.tiltAlgHom f).comp φ) =
      f.toRingHom.toMonoidHom.comp (rootSystemOfHom ω hx φ) :=
  MonoidHom.ext fun n ↦ by
    simp only [rootSystemOfHom_apply, AlgHom.comp_apply, tiltAlgHom_apply, PreTilt.untilt_natural,
      MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-- The shift of periodic sequences multiplies the root system of `φ` by `ω`: the untilt of
`φ (shift (x n))` is `ω n * (φ (x n))♯`. -/
theorem untilt_map_shift {r : Multiplicative ℚ≥0 →* c.ProdRing}
    {x : Multiplicative ℚ≥0 → Per c} (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (φ : Per c →ₐ[PreTilt R p] d.TiltRing) (n : Multiplicative ℚ≥0) :
    (φ (periodicSequences.shift (PreTilt R p) c.TiltRing (x n))).untilt =
      d.structureMap (ω n) * rootSystemOfHom ω hx φ n := by
  refine untilt_map_eq_mul_of_forall φ _ _ (x n) fun k ↦ ?_
  have h : ((periodicSequences.shift (PreTilt R p) c.TiltRing (x n)).val k).untilt =
      c.structureMap (ω n) * ((x n).val k).untilt := by
    simp [hx, pow_succ', mul_assoc]
  rw [h, map_mul, ← RingHom.comp_apply, toRingHom_comp_structureMap]

/-- Let `r` be a character of `ℚ≥0` in the ring of `c` such that every map of tests `c ⟶ d` sends
`r 1` to an element that is nonzero in every cell of `d`, as is the case when `r 1` is a unit. Let
the periodic sequences `x n` lift `k ↦ ω n ^ k * r n`, and let the `ω a` be primitive roots of
unity of order the denominator of `a` in every cell of `d`. Sending `φ` to
`(rootSystemOfHom φ, baseOfHom φ)` is a bijection from the algebra maps from the periodic sequences
over the tilt of `c` to the tilt of `d` onto the pairs of a character `u` of `ℚ≥0` in the ring of
`d` and a map of tests `f : c ⟶ d` with `u 1 = f (r 1)`. -/
noncomputable def rootSystemEquiv {r : Multiplicative ℚ≥0 →* c.ProdRing}
    (hr : ∀ (f : c ⟶ d) (j : d.Index), f.toRingHom (r (ofAdd 1)) j ≠ 0)
    {x : Multiplicative ℚ≥0 → Per c}
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (hω : ∀ (j : d.Index) (a : Multiplicative ℚ≥0),
      IsPrimitiveRoot (d.structureMap (ω a) j) a.toAdd.den) :
    (Per c →ₐ[PreTilt R p] d.TiltRing) ≃
      { q : (Multiplicative ℚ≥0 →* d.ProdRing) × (c ⟶ d) //
        q.1 (ofAdd 1) = q.2.toRingHom (r (ofAdd 1)) } :=
  Equiv.ofBijective
    (fun φ ↦ ⟨(rootSystemOfHom ω hx φ, baseOfHom φ), rootSystemOfHom_ofAdd_one hx
      (funext fun j ↦ IsPrimitiveRoot.one_right_iff.1 (by simpa using hω j (ofAdd 1))) φ⟩) <|
    (Function.bijective_iff_existsUnique _).2 fun ⟨⟨u, f⟩, hu⟩ ↦ by
      obtain ⟨φ, ⟨h₁, h₂⟩, h_uniq⟩ :=
        existsUnique_baseOfHom_eq_and_untilt_eq ω r x hx f u hu (hr f) hω
      exact ⟨φ, Subtype.ext (Prod.ext (MonoidHom.ext h₂) h₁), fun ψ hψ ↦
        h_uniq ψ ⟨congrArg (fun q ↦ q.val.2) hψ, fun n ↦ congrArg (fun q ↦ q.val.1 n) hψ⟩⟩

@[simp]
theorem rootSystemEquiv_apply_fst {r : Multiplicative ℚ≥0 →* c.ProdRing}
    (hr : ∀ (f : c ⟶ d) (j : d.Index), f.toRingHom (r (ofAdd 1)) j ≠ 0)
    {x : Multiplicative ℚ≥0 → Per c}
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (hω : ∀ (j : d.Index) (a : Multiplicative ℚ≥0),
      IsPrimitiveRoot (d.structureMap (ω a) j) a.toAdd.den)
    (φ : Per c →ₐ[PreTilt R p] d.TiltRing) :
    (rootSystemEquiv hr hx hω φ).val.1 = rootSystemOfHom ω hx φ :=
  (rfl)

@[simp]
theorem rootSystemEquiv_apply_snd {r : Multiplicative ℚ≥0 →* c.ProdRing}
    (hr : ∀ (f : c ⟶ d) (j : d.Index), f.toRingHom (r (ofAdd 1)) j ≠ 0)
    {x : Multiplicative ℚ≥0 → Per c}
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (hω : ∀ (j : d.Index) (a : Multiplicative ℚ≥0),
      IsPrimitiveRoot (d.structureMap (ω a) j) a.toAdd.den)
    (φ : Per c →ₐ[PreTilt R p] d.TiltRing) :
    (rootSystemEquiv hr hx hω φ).val.2 = baseOfHom φ :=
  (rfl)

/-- The root system of the map `φ` that `rootSystemEquiv` attaches to a pair `(u, f)` is `u`. -/
@[simp]
theorem rootSystemOfHom_rootSystemEquiv_symm {r : Multiplicative ℚ≥0 →* c.ProdRing}
    (hr : ∀ (f : c ⟶ d) (j : d.Index), f.toRingHom (r (ofAdd 1)) j ≠ 0)
    {x : Multiplicative ℚ≥0 → Per c}
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (hω : ∀ (j : d.Index) (a : Multiplicative ℚ≥0),
      IsPrimitiveRoot (d.structureMap (ω a) j) a.toAdd.den)
    (q : { q : (Multiplicative ℚ≥0 →* d.ProdRing) × (c ⟶ d) //
      q.1 (ofAdd 1) = q.2.toRingHom (r (ofAdd 1)) }) :
    rootSystemOfHom ω hx ((rootSystemEquiv hr hx hω).symm q) = q.val.1 := by
  rw [← rootSystemEquiv_apply_fst hr hx hω, Equiv.apply_symm_apply]

/-- The map of tests under the map `φ` that `rootSystemEquiv` attaches to a pair `(u, f)` is
`f`. -/
@[simp]
theorem baseOfHom_rootSystemEquiv_symm {r : Multiplicative ℚ≥0 →* c.ProdRing}
    (hr : ∀ (f : c ⟶ d) (j : d.Index), f.toRingHom (r (ofAdd 1)) j ≠ 0)
    {x : Multiplicative ℚ≥0 → Per c}
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (hω : ∀ (j : d.Index) (a : Multiplicative ℚ≥0),
      IsPrimitiveRoot (d.structureMap (ω a) j) a.toAdd.den)
    (q : { q : (Multiplicative ℚ≥0 →* d.ProdRing) × (c ⟶ d) //
      q.1 (ofAdd 1) = q.2.toRingHom (r (ofAdd 1)) }) :
    baseOfHom ((rootSystemEquiv hr hx hω).symm q) = q.val.2 := by
  rw [← rootSystemEquiv_apply_snd hr hx hω, Equiv.apply_symm_apply]

/-- Precomposing with the shift multiplies the root system by `ω`, read in the ring of `d`. -/
@[simp]
theorem rootSystemOfHom_comp_shift {r : Multiplicative ℚ≥0 →* c.ProdRing}
    {x : Multiplicative ℚ≥0 → Per c} (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
      ((x n).val k).untilt = c.structureMap (ω n) ^ k * r n)
    (φ : Per c →ₐ[PreTilt R p] d.TiltRing) :
    rootSystemOfHom ω hx (φ.comp (periodicSequences.shift (PreTilt R p) c.TiltRing)) =
      d.structureMap.toMonoidHom.comp ω * rootSystemOfHom ω hx φ :=
  MonoidHom.ext fun n ↦ untilt_map_shift hx φ n

end RootSystemOfHom

end Base

end TauCeti.PadicTest

