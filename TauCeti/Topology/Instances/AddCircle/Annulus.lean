/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Field.Periodic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Topology.Instances.AddCircle.Coe
import TauCeti.Algebra.AddCircle
import TauCeti.Topology.Instances.AddCircle.Lift
import TauCeti.Topology.Order.IntermediateValue

/-!
# Maps of the strip commuting with the deck translation

The product `AddCircle ℓ × Y` is the quotient of the strip `ℝ × Y` by the deck translation
`(x, y) ↦ (x + ℓ, y)`; we call it the strip quotient. It is a closed annulus when `ℓ ≠ 0` and `Y`
is a nondegenerate closed interval, but nothing here assumes this. This file studies maps `F` of
the strip that commute with the deck translation, `F (x + ℓ, y) = (F₁(x, y) + ℓ, F₂(x, y))`. They
commute with every integer power of the deck translation, and a homeomorphism of the strip
commuting with it induces a homeomorphism of the strip quotient. For a nonzero period, a
continuous such map takes every real value in the first coordinate along every horizontal line, so
a homeomorphism mapping a horizontal line into itself maps it onto itself, increasingly.

## Main definitions

* `TauCeti.stripDeck ℓ m Y`: the deck translation `(x, y) ↦ (x + m ℓ, y)` of the strip.
* `TauCeti.stripReflection Y`: the reflection `(x, y) ↦ (-x, y)` of the strip.
* `Homeomorph.annulusHomeomorphOfLift F hF`: the homeomorphism of the strip quotient
  `AddCircle ℓ × Y` induced by a homeomorphism `F` of the strip commuting with the deck translation.

## Main results

* `TauCeti.apply_add_int_mul_of_apply_add`: a map commuting with the deck translation commutes
  with all of its integer powers; `TauCeti.apply_add_int_mul_of_apply_add_on_line` is the version
  along a single horizontal line, and `TauCeti.apply_add_intCast_of_apply_add_on_band` and
  `TauCeti.symm_apply_add_intCast_of_apply_add_on_band` the versions on a band `ℝ × J` of the
  plane, for a map and for the inverse of a homeomorphism.
* `TauCeti.exists_fst_mem_Ico_apply_eq_self_of_apply_add_on_band`: a fixed point of such a map on
  a band translates by an integer into `[0, 1) × J`, keeping its image in the annulus.
* `TauCeti.mem_of_prodMap_coe_eq`: a subset of the strip preserved by the deck translation contains,
  with a point, every point with the same class in the strip quotient. Conversely, by
  `TauCeti.mk_add_mem_preimage_prodMap_coe_iff`, the preimage in the strip of a subset of the strip
  quotient is preserved by the deck translation.
* `TauCeti.trans_apply_add_of_apply_add`, `Homeomorph.annulusHomeomorphOfLift_trans`,
  `Homeomorph.annulusHomeomorphOfLift_symm`, `Homeomorph.annulusHomeomorphOfLift_refl`: the
  induced homeomorphism respects composition, inverses and the identity.
* `Homeomorph.apply_mem_preimage_prodMap_coe_iff`: if the induced homeomorphism preserves a subset
  of the strip quotient, then the homeomorphism of the strip preserves its preimage.
* `Homeomorph.eq_annulusHomeomorphOfLift`: the induced homeomorphism is the only homeomorphism of
  the strip quotient sending the class of `(x, y)` to the class of `F (x, y)`.
* `TauCeti.trans_stripDeck_apply_add_of_apply_add`,
  `Homeomorph.annulusHomeomorphOfLift_trans_stripDeck`: composing with a deck translation preserves
  commuting with the deck translation and does not change the induced homeomorphism.
* `TauCeti.prodMap_apply_coe_eq_of_lift`: if a map of the fibres carries a lift of `f` to a lift of
  `g` at a point of the strip, then it carries `f` to `g` at the class of this point.
* `TauCeti.mapsTo_graph_iff_of_lift`: a map with a lift over the graph of `ψ : AddCircle ℓ → Y` maps
  this graph into itself exactly when the lift does.
* `TauCeti.eventually_forall_snd_apply_mem_of_apply_add`: for `ℓ > 0` and a continuous such map,
  a tube lemma uniform in `x`.
* `TauCeti.image_setOf_snd_eq_of_apply_add`: for `ℓ ≠ 0`, a map of the strip commuting with the
  deck translation, continuous along a horizontal line and mapping it into itself, maps it onto
  itself.
* `TauCeti.snd_apply_mem_iff_of_apply_add`: for `ℓ ≠ 0`, an injective such map preserving the
  height off a band `ℝ × J` preserves that band.
* `TauCeti.surjective_fst_apply_of_apply_add`, `TauCeti.strictMono_fst_of_mapsTo_line`,
  `TauCeti.snd_symm_apply_of_mapsTo_line`: for `ℓ ≠ 0`, a homeomorphism of the strip commuting
  with the deck translation and mapping a horizontal line into itself restricts to an increasing
  homeomorphism of that line.
* `Homeomorph.image_annulusHomeomorphOfLift_of_mapsTo_line`: the induced homeomorphism of the
  strip quotient then maps the image `{z | z.2 = y}` of that line onto itself.
-/

public section

open Function Set

namespace TauCeti

variable {Y : Type*} {ℓ : ℝ}

/-- A map of the strip commuting with the deck translation `(x, y) ↦ (x + ℓ, y)` along the
horizontal line at height `y` commutes along that line with all of its integer powers. -/
theorem apply_add_int_mul_of_apply_add_on_line {F : ℝ × Y → ℝ × Y} {y : Y}
    (hF : ∀ x : ℝ, F (x + ℓ, y) = ((F (x, y)).1 + ℓ, (F (x, y)).2)) (n : ℤ) (x : ℝ) :
    F (x + n * ℓ, y) = ((F (x, y)).1 + n * ℓ, (F (x, y)).2) :=
  Prod.ext
    (AddCircle.lift_add_int_mul (F := fun x ↦ (F (x, y)).1)
      (fun x ↦ congrArg Prod.fst (hF x)) x n)
    (Periodic.int_mul (f := fun x ↦ (F (x, y)).2)
      (fun x ↦ by simpa using congrArg Prod.snd (hF x)) n x)

/-- A map of the strip commuting with the deck translation `(x, y) ↦ (x + ℓ, y)` commutes with all
of its integer powers. -/
theorem apply_add_int_mul_of_apply_add {F : ℝ × Y → ℝ × Y}
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) (n : ℤ) (x : ℝ) (y : Y) :
    F (x + n * ℓ, y) = ((F (x, y)).1 + n * ℓ, (F (x, y)).2) :=
  apply_add_int_mul_of_apply_add_on_line (fun x ↦ hF (x, y)) n x

/-- A map of the plane commuting with the deck translation `(x, y) ↦ (x + 1, y)` on a band `ℝ × J`
commutes with every integer translation `(x, y) ↦ (x + k, y)` there. -/
theorem apply_add_intCast_of_apply_add_on_band {J : Set ℝ} {f : ℝ × ℝ → ℝ × ℝ}
    (hf : ∀ q ∈ Prod.snd ⁻¹' J, f (q + (1, 0)) = f q + (1, 0)) (k : ℤ) {q : ℝ × ℝ}
    (hq : q ∈ Prod.snd ⁻¹' J) : f (q + ((k : ℝ), 0)) = f q + ((k : ℝ), 0) := by
  have h := apply_add_int_mul_of_apply_add_on_line (ℓ := 1) (y := q.2)
    (fun x ↦ by simpa [Prod.ext_iff] using hf (x, q.2) hq) k q.1
  rw [mul_one] at h
  rw [show q + ((k : ℝ), 0) = (q.1 + k, q.2) by ext <;> simp, h]
  ext <;> simp

/-- A fixed point `p` in a band `ℝ × J` of a map of the plane commuting with the deck translation
`(x, y) ↦ (x + 1, y)` there translates by an integer to a fixed point `p'` with `p'.1 ∈ [0, 1)` and
the same second coordinate, which has the same image as `p` in the annulus `(ℝ / ℤ) × ℝ`. -/
theorem exists_fst_mem_Ico_apply_eq_self_of_apply_add_on_band {J : Set ℝ} {f : ℝ × ℝ → ℝ × ℝ}
    (hf : ∀ q ∈ Prod.snd ⁻¹' J, f (q + (1, 0)) = f q + (1, 0)) {p : ℝ × ℝ}
    (hp : p ∈ Prod.snd ⁻¹' J) (hfix : f p = p) :
    ∃ p' : ℝ × ℝ, p'.1 ∈ Ico (0 : ℝ) 1 ∧ p'.2 = p.2 ∧ f p' = p' ∧
      Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) id p' = Prod.map (↑) id p := by
  refine ⟨p + (((-⌊p.1⌋ : ℤ) : ℝ), 0), ?_, by simp, ?_, ?_⟩
  · simp only [Prod.fst_add, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · rw [apply_add_intCast_of_apply_add_on_band hf _ hp, hfix]
  · refine Prod.ext ?_ (by simp)
    exact QuotientAddGroup.mk_add_of_mem _ (AddSubgroup.mem_zmultiples_iff.2 ⟨-⌊p.1⌋, by simp⟩)

/-- For a nonzero period, the first coordinate of a map of the strip commuting with the deck
translation and continuous along a horizontal line takes every real value along that line. -/
theorem surjective_fst_apply_of_apply_add {F : ℝ × Y → ℝ × Y} (hℓ : ℓ ≠ 0)
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) {y : Y}
    (hc : Continuous fun x : ℝ => (F (x, y)).1) :
    Surjective fun x : ℝ => (F (x, y)).1 :=
  hc.surjective_of_forall_add_eq_add hℓ fun x ↦ congrArg Prod.fst (hF (x, y))

/-- For a nonzero period, a map of the strip commuting with the deck translation, continuous along
the horizontal line at height `y` and mapping that line into itself, maps it onto itself. -/
theorem image_setOf_snd_eq_of_apply_add {F : ℝ × Y → ℝ × Y} (hℓ : ℓ ≠ 0)
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) {y : Y}
    (hc : Continuous fun x : ℝ => (F (x, y)).1) (hy : ∀ x : ℝ, (F (x, y)).2 = y) :
    F '' {p | p.2 = y} = {p | p.2 = y} := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp ↦ ?_) fun q hq ↦ ?_
  · obtain ⟨x, y'⟩ := p
    simp only [mem_ofPred_eq, mem_preimage] at hp ⊢
    exact hp ▸ hy x
  · obtain ⟨x, hx⟩ := surjective_fst_apply_of_apply_add hℓ hF hc q.1
    exact ⟨(x, y), rfl, Prod.ext hx ((hy x).trans hq.symm)⟩

/-- For a nonzero period, an injective map of the strip commuting with the deck translation,
continuous along horizontal lines and preserving the height off a set `J` of heights, preserves the
band `ℝ × J`: it maps a point into the band exactly when the point lies in it. -/
theorem snd_apply_mem_iff_of_apply_add {F : ℝ × Y → ℝ × Y} (hℓ : ℓ ≠ 0)
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    (hc : ∀ y : Y, Continuous fun x : ℝ => (F (x, y)).1) (hinj : Injective F) {J : Set Y}
    (hout : ∀ p : ℝ × Y, p.2 ∉ J → (F p).2 = p.2) (p : ℝ × Y) : (F p).2 ∈ J ↔ p.2 ∈ J := by
  refine ⟨fun h ↦ by_contra fun hp ↦ hp (hout p hp ▸ h), fun hp ↦ by_contra fun h ↦ ?_⟩
  -- The horizontal line through `F p` is mapped onto itself, so `p` lies on it.
  obtain ⟨q, hq, hqp⟩ := (image_setOf_snd_eq_of_apply_add hℓ hF (hc (F p).2)
    fun _ ↦ hout _ h).symm.subset (show F p ∈ {q : ℝ × Y | q.2 = (F p).2} from rfl)
  rw [hinj hqp] at hq
  exact h (hq ▸ hp)

/-- For a map `F` of the strip commuting with the deck translation and a fixed height `y`, the
function of `x : ℝ` sending `x` to `F (x, y)` with its first coordinate reduced modulo `ℓ` is
`ℓ`-periodic. -/
theorem periodic_coe_apply_of_apply_add {F : ℝ × Y → ℝ × Y}
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) (y : Y) :
    Periodic (fun x : ℝ => Prod.map ((↑) : ℝ → AddCircle ℓ) id (F (x, y))) ℓ := by
  intro x
  refine Prod.ext ?_ ?_ <;> simp [hF (x, y)]

/-- Let `F` and `G` be lifts of `f` and `g` at the points `(x, y)` and `(x, i y)`. If the map of the
fibres `i : Y → Z` carries `F (x, y)` to `G (x, i y)`, then it carries the value of `f` at the class
of `(x, y)` to that of `g` at the class of `(x, i y)`. -/
theorem prodMap_apply_coe_eq_of_lift {Z : Type*} {i : Y → Z} {f : AddCircle ℓ × Y → AddCircle ℓ × Y}
    {g : AddCircle ℓ × Z → AddCircle ℓ × Z} {F : ℝ × Y → ℝ × Y} {G : ℝ × Z → ℝ × Z} {x : ℝ} {y : Y}
    (hf : f ((x : AddCircle ℓ), y) = (((F (x, y)).1 : AddCircle ℓ), (F (x, y)).2))
    (hg : g ((x : AddCircle ℓ), i y) = (((G (x, i y)).1 : AddCircle ℓ), (G (x, i y)).2))
    (h : Prod.map id i (F (x, y)) = G (x, i y)) :
    Prod.map id i (f ((x : AddCircle ℓ), y)) = g ((x : AddCircle ℓ), i y) := by
  rw [hf, hg, ← h]
  simp only [Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq]

/-- Let `F` be a lift of `f` at the points `(x, ψ x)` over the graph of `ψ : AddCircle ℓ → Y`. Then
`f` maps the graph of `ψ` into itself exactly when `F` maps every point `(x, ψ x)` to a point of the
same form. -/
theorem mapsTo_graph_iff_of_lift {f : AddCircle ℓ × Y → AddCircle ℓ × Y} {F : ℝ × Y → ℝ × Y}
    {ψ : AddCircle ℓ → Y} (hf : ∀ x : ℝ, f ((x : AddCircle ℓ), ψ x) =
      (((F (x, ψ x)).1 : AddCircle ℓ), (F (x, ψ x)).2)) :
    MapsTo f {z | z.2 = ψ z.1} {z | z.2 = ψ z.1} ↔
      ∀ x : ℝ, (F (x, ψ x)).2 = ψ (F (x, ψ x)).1 := by
  have h (x : ℝ) : f ((x : AddCircle ℓ), ψ x) ∈ {z | z.2 = ψ z.1} ↔
      (F (x, ψ x)).2 = ψ (F (x, ψ x)).1 := by
    rw [hf, mem_ofPred_eq]
  refine ⟨fun hψ x ↦ (h x).1 (hψ rfl), ?_⟩
  rintro hψ ⟨θ, y⟩ hy
  obtain rfl : y = ψ θ := hy
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact (h x).2 (hψ x)

/-- A subset of the strip preserved by the deck translation contains, with a point, all the points
of the strip with the same class in the strip quotient. -/
theorem mem_of_prodMap_coe_eq {P : Set (ℝ × Y)}
    (hP : ∀ p : ℝ × Y, (p.1 + ℓ, p.2) ∈ P ↔ p ∈ P) {p p' : ℝ × Y}
    (h : Prod.map ((↑) : ℝ → AddCircle ℓ) id p = Prod.map (↑) id p') (hp : p ∈ P) : p' ∈ P := by
  obtain ⟨n, hn⟩ := AddCircle.coe_eq_coe_iff_exists_zsmul.1 (congrArg Prod.fst h).symm
  have hper : Periodic (fun x ↦ (x, p.2) ∈ P) ℓ := fun x ↦ propext (hP (x, p.2))
  have h2 : p' = (p.1 + n • ℓ, p.2) :=
    Prod.ext (by simp only [hn, add_sub_cancel]) (congrArg Prod.snd h).symm
  rw [h2]
  exact (hper.zsmul n p.1).symm ▸ hp

/-- The preimage in the strip of a subset of the strip quotient is preserved by the deck
translation. -/
theorem mk_add_mem_preimage_prodMap_coe_iff {U : Set (AddCircle ℓ × Y)} (p : ℝ × Y) :
    (p.1 + ℓ, p.2) ∈ Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U ↔
      p ∈ Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U := by
  simp [Prod.map]

variable [TopologicalSpace Y]

/-- The inverse of a homeomorphism of the strip commuting with the deck translation commutes with
it too. -/
theorem symm_apply_add_of_apply_add {F : ℝ × Y ≃ₜ ℝ × Y}
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) (p : ℝ × Y) :
    F.symm (p.1 + ℓ, p.2) = ((F.symm p).1 + ℓ, (F.symm p).2) := by
  apply F.injective
  rw [F.apply_symm_apply, hF, F.apply_symm_apply]

/-- The inverse of a homeomorphism of the plane commuting with the deck translation on a band
`ℝ × J` commutes with every integer translation at the points it sends into `ℝ × J`. -/
theorem symm_apply_add_intCast_of_apply_add_on_band {J : Set ℝ} {e : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (he : ∀ q ∈ Prod.snd ⁻¹' J, e (q + (1, 0)) = e q + (1, 0)) (k : ℤ) {q : ℝ × ℝ}
    (hq : e.symm q ∈ Prod.snd ⁻¹' J) : e.symm (q + ((k : ℝ), 0)) = e.symm q + ((k : ℝ), 0) := by
  rw [Homeomorph.symm_apply_eq, apply_add_intCast_of_apply_add_on_band he k hq,
    Homeomorph.apply_symm_apply]

variable (ℓ) in
/-- The deck translation `(x, y) ↦ (x + m ℓ, y)` of the strip `ℝ × Y`. -/
def stripDeck (m : ℤ) (Y : Type*) [TopologicalSpace Y] : ℝ × Y ≃ₜ ℝ × Y :=
  (Homeomorph.addRight ((m : ℝ) * ℓ)).prodCongr (Homeomorph.refl Y)

/-- The deck translation shifts the first coordinate by `m ℓ`. -/
@[simp]
theorem stripDeck_apply (m : ℤ) (p : ℝ × Y) : stripDeck ℓ m Y p = (p.1 + m * ℓ, p.2) :=
  (rfl)

/-- The inverse deck translation shifts the first coordinate by `-m ℓ`. -/
@[simp]
theorem stripDeck_symm_apply (m : ℤ) (p : ℝ × Y) :
    (stripDeck ℓ m Y).symm p = (p.1 - m * ℓ, p.2) := by
  rw [Homeomorph.symm_apply_eq, stripDeck_apply, sub_add_cancel]

variable (ℓ Y) in
/-- The deck translation by `0` is the identity. -/
@[simp]
theorem stripDeck_zero : stripDeck ℓ 0 Y = Homeomorph.refl (ℝ × Y) :=
  Homeomorph.ext fun p ↦ by simp

/-- The inverse of the deck translation by `m` is the deck translation by `-m`. -/
theorem stripDeck_symm (m : ℤ) : (stripDeck ℓ m Y).symm = stripDeck ℓ (-m) Y :=
  Homeomorph.ext fun p ↦ by simp [sub_eq_add_neg]

/-- Successive deck translations by `m` and `m'` are the deck translation by `m + m'`. -/
@[simp]
theorem stripDeck_trans_stripDeck (m m' : ℤ) :
    (stripDeck ℓ m Y).trans (stripDeck ℓ m' Y) = stripDeck ℓ (m + m') Y :=
  Homeomorph.ext fun p ↦ by simp [add_mul, add_assoc]

/-- The reflection `(x, y) ↦ (-x, y)` of the strip `ℝ × Y`. -/
def stripReflection (Y : Type*) [TopologicalSpace Y] : ℝ × Y ≃ₜ ℝ × Y :=
  (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl Y)

@[simp]
theorem stripReflection_apply (p : ℝ × Y) : stripReflection Y p = (-p.1, p.2) := (rfl)

@[simp]
theorem stripReflection_symm : (stripReflection Y).symm = stripReflection Y :=
  Homeomorph.ext fun p ↦ by rw [Homeomorph.symm_apply_eq]; simp

/-- The reflection is an involution. -/
@[simp]
theorem preimage_preimage_stripReflection (U : Set (ℝ × Y)) :
    stripReflection Y ⁻¹' (stripReflection Y ⁻¹' U) = U := by
  ext p
  simp

/-- The reflection preserves every set `ℝ × t`. -/
@[simp]
theorem preimage_stripReflection_univ_prod (t : Set Y) :
    stripReflection Y ⁻¹' (univ ×ˢ t) = univ ×ˢ t := by
  ext p
  simp

/-- The reflection maps every set `ℝ × t` into itself. -/
theorem mapsTo_stripReflection {t : Set Y} :
    MapsTo (stripReflection Y) (univ ×ˢ t) (univ ×ˢ t) := fun p hp ↦ by
  simpa using hp

/-- The composition of two maps of the strip commuting with the deck translation commutes with it
too. -/
theorem trans_apply_add_of_apply_add {F G : ℝ × Y ≃ₜ ℝ × Y}
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    (hG : ∀ p : ℝ × Y, G (p.1 + ℓ, p.2) = ((G p).1 + ℓ, (G p).2)) (p : ℝ × Y) :
    F.trans G (p.1 + ℓ, p.2) = ((F.trans G p).1 + ℓ, (F.trans G p).2) := by
  simp only [Homeomorph.trans_apply, hF p, hG]

/-- Composing a homeomorphism of the strip commuting with the deck translation with a deck
translation gives a homeomorphism commuting with it too. -/
theorem trans_stripDeck_apply_add_of_apply_add {F : ℝ × Y ≃ₜ ℝ × Y}
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) (m : ℤ) (p : ℝ × Y) :
    F.trans (stripDeck ℓ m Y) (p.1 + ℓ, p.2) =
      ((F.trans (stripDeck ℓ m Y) p).1 + ℓ, (F.trans (stripDeck ℓ m Y) p).2) := by
  simp [hF p, add_right_comm]

/-- For a nonzero period, a homeomorphism of the strip commuting with the deck translation and
mapping the horizontal line at height `y` into itself is strictly increasing along that line. -/
theorem strictMono_fst_of_mapsTo_line {F : ℝ × Y ≃ₜ ℝ × Y} (hℓ : ℓ ≠ 0)
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) {y : Y}
    (hy : ∀ x : ℝ, (F (x, y)).2 = y) : StrictMono fun x : ℝ => (F (x, y)).1 := by
  have hc : Continuous fun x : ℝ => (F (x, y)).1 := by fun_prop
  have hi : Injective fun x : ℝ => (F (x, y)).1 := by
    intro x x' h
    have : F (x, y) = F (x', y) := Prod.ext h (by rw [hy, hy])
    simpa using F.injective this
  refine (hc.strictMono_of_inj hi).resolve_right fun hanti => ?_
  have h1 := apply_add_int_mul_of_apply_add hF 1 0 y
  simp only [Int.cast_one, one_mul, zero_add] at h1
  have h2 : (F (ℓ, y)).1 = (F (0, y)).1 + ℓ := by rw [h1]
  rcases hℓ.lt_or_gt with h | h
  · have := hanti h
    simp only at this
    linarith
  · have := hanti h
    simp only at this
    linarith

/-- For a nonzero period, the inverse of a homeomorphism of the strip commuting with the deck
translation and mapping the horizontal line at height `y` into itself maps that line into itself. -/
theorem snd_symm_apply_of_mapsTo_line {F : ℝ × Y ≃ₜ ℝ × Y} (hℓ : ℓ ≠ 0)
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) {y : Y}
    (hy : ∀ x : ℝ, (F (x, y)).2 = y) (x : ℝ) : (F.symm (x, y)).2 = y := by
  obtain ⟨x', hx'⟩ := surjective_fst_apply_of_apply_add hℓ hF (y := y) (by fun_prop) x
  rw [show (x, y) = F (x', y) from Prod.ext hx'.symm (hy x').symm, F.symm_apply_apply]

open Filter Topology in
/-- **Tube lemma for maps commuting with the deck translation.** For a positive period and a
continuous map `F` of the strip commuting with the deck translation, if the image of the horizontal
line at height `y₀` has all its heights in an open set `U`, then so does the image of every
horizontal line at a height close enough to `y₀`, uniformly in `x`. By periodicity
(`Function.Periodic.exists_mem_Ico₀`) it suffices to treat `x` in the compact period `[0, ℓ]`. -/
theorem eventually_forall_snd_apply_mem_of_apply_add {F : ℝ × Y → ℝ × Y} (hFc : Continuous F)
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) (hℓ : 0 < ℓ) {y₀ : Y}
    {U : Set Y} (hU : IsOpen U) (h : ∀ x, (F (x, y₀)).2 ∈ U) :
    ∀ᶠ y in 𝓝 y₀, ∀ x, (F (x, y)).2 ∈ U := by
  have hgc : Continuous fun z : Y × ℝ => (F (z.2, z.1)).2 := by fun_prop
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ Icc 0 ℓ, (F (x, y)).2 ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x _ =>
      (hgc.tendsto (y₀, x)).eventually_mem (hU.mem_nhds (h x))
  filter_upwards [hev] with y hy x
  have hp : Function.Periodic (fun x => (F (x, y)).2) ℓ := fun x => by simp [hF (x, y)]
  obtain ⟨x', hx', hx⟩ := hp.exists_mem_Ico₀ hℓ x
  exact hx ▸ hy x' (Ico_subset_Icc_self hx')

end TauCeti

namespace Homeomorph

open TauCeti

variable {Y : Type*} [TopologicalSpace Y] {ℓ : ℝ}

/-- The homeomorphism of the strip quotient `AddCircle ℓ × Y` induced by a homeomorphism `F` of
the strip `ℝ × Y` commuting with the deck translation `(x, y) ↦ (x + ℓ, y)`: it sends the class
of `(x, y)` to the class of `F (x, y)` (`Homeomorph.annulusHomeomorphOfLift_coe`). -/
def annulusHomeomorphOfLift (F : ℝ × Y ≃ₜ ℝ × Y)
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) :
    AddCircle ℓ × Y ≃ₜ AddCircle ℓ × Y where
  toFun := AddCircle.liftProd (fun x y ↦ Prod.map ((↑) : ℝ → AddCircle ℓ) id (F (x, y)))
    (by have := F.continuous; fun_prop) (periodic_coe_apply_of_apply_add hF)
  invFun := AddCircle.liftProd (fun x y ↦ Prod.map ((↑) : ℝ → AddCircle ℓ) id (F.symm (x, y)))
    (by have := F.symm.continuous; fun_prop)
    (periodic_coe_apply_of_apply_add (symm_apply_add_of_apply_add hF))
  left_inv := by
    rintro ⟨θ, y⟩
    induction θ using QuotientAddGroup.induction_on with | H x => ?_
    simp [Prod.map]
  right_inv := by
    rintro ⟨θ, y⟩
    induction θ using QuotientAddGroup.induction_on with | H x => ?_
    simp [Prod.map]
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

variable {F : ℝ × Y ≃ₜ ℝ × Y}

/-- The induced homeomorphism of the strip quotient sends the class of `(x, y)` to the class of
`F (x, y)`. -/
@[simp]
theorem annulusHomeomorphOfLift_coe
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) (x : ℝ) (y : Y) :
    F.annulusHomeomorphOfLift hF ((x : AddCircle ℓ), y) =
      (((F (x, y)).1 : AddCircle ℓ), (F (x, y)).2) :=
  AddCircle.liftProd_coe _ _ _ x y

/-- If the induced homeomorphism of the strip quotient preserves `U`, then `F` preserves the
preimage of `U` in the strip. -/
theorem apply_mem_preimage_prodMap_coe_iff
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) {U : Set (AddCircle ℓ × Y)}
    (hU : ∀ z, F.annulusHomeomorphOfLift hF z ∈ U ↔ z ∈ U) (p : ℝ × Y) :
    F p ∈ Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U ↔
      p ∈ Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U := by
  have := hU (p.1, p.2)
  rwa [annulusHomeomorphOfLift_coe] at this

/-- The inverse of the induced homeomorphism of the strip quotient is induced by the inverse of
`F`. Simp normalizes the inverse with `Homeomorph.annulusHomeomorphOfLift_symm` instead. -/
theorem annulusHomeomorphOfLift_symm_coe
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) (x : ℝ) (y : Y) :
    (F.annulusHomeomorphOfLift hF).symm ((x : AddCircle ℓ), y) =
      (((F.symm (x, y)).1 : AddCircle ℓ), (F.symm (x, y)).2) :=
  AddCircle.liftProd_coe _ _ _ x y

/-- The induced homeomorphism of the strip quotient is the only homeomorphism `H` of the strip
quotient sending the class of `(x, y)` to the class of `F (x, y)`. -/
theorem eq_annulusHomeomorphOfLift
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    {H : AddCircle ℓ × Y ≃ₜ AddCircle ℓ × Y}
    (hHF : ∀ (x : ℝ) (y : Y), H ((x : AddCircle ℓ), y) =
      (((F (x, y)).1 : AddCircle ℓ), (F (x, y)).2)) :
    H = F.annulusHomeomorphOfLift hF := by
  ext ⟨θ, y⟩
  all_goals
    induction θ using QuotientAddGroup.induction_on with | H x => ?_
    simp [hHF]

/-- The inverse of the induced homeomorphism of the strip quotient is induced by the inverse of
`F`. -/
@[simp]
theorem annulusHomeomorphOfLift_symm
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) :
    (F.annulusHomeomorphOfLift hF).symm =
      F.symm.annulusHomeomorphOfLift (symm_apply_add_of_apply_add hF) :=
  (rfl)

/-- The identity of the strip induces the identity of the strip quotient. -/
@[simp]
theorem annulusHomeomorphOfLift_refl
    (hF : ∀ p : ℝ × Y, Homeomorph.refl (ℝ × Y) (p.1 + ℓ, p.2) =
      ((Homeomorph.refl (ℝ × Y) p).1 + ℓ, (Homeomorph.refl (ℝ × Y) p).2)) :
    (Homeomorph.refl (ℝ × Y)).annulusHomeomorphOfLift hF = Homeomorph.refl _ :=
  (eq_annulusHomeomorphOfLift hF fun _ _ ↦ rfl).symm

/-- The homeomorphism of the strip quotient induced by `F.trans G` is the composition of those
induced by `F` and `G`. -/
@[simp]
theorem annulusHomeomorphOfLift_trans {G : ℝ × Y ≃ₜ ℝ × Y}
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    (hG : ∀ p : ℝ × Y, G (p.1 + ℓ, p.2) = ((G p).1 + ℓ, (G p).2)) :
    (F.trans G).annulusHomeomorphOfLift (trans_apply_add_of_apply_add hF hG) =
      (F.annulusHomeomorphOfLift hF).trans (G.annulusHomeomorphOfLift hG) :=
  (eq_annulusHomeomorphOfLift _ fun _ _ ↦ by simp).symm

/-- Composing `F` with a deck translation does not change the induced homeomorphism of the strip
quotient. The proof that `F` commutes with the deck translation is recovered from `h` by composing
with the inverse deck translation, so simp fixes every argument by matching the left-hand side. -/
@[simp]
theorem annulusHomeomorphOfLift_trans_stripDeck (m : ℤ)
    (h : ∀ p : ℝ × Y, F.trans (stripDeck ℓ m Y) (p.1 + ℓ, p.2) =
      ((F.trans (stripDeck ℓ m Y) p).1 + ℓ, (F.trans (stripDeck ℓ m Y) p).2)) :
    (F.trans (stripDeck ℓ m Y)).annulusHomeomorphOfLift h =
      F.annulusHomeomorphOfLift (by
        simpa using trans_stripDeck_apply_add_of_apply_add h (-m)) := by
  ext ⟨θ, y⟩
  all_goals
    induction θ using QuotientAddGroup.induction_on with | H x => ?_
    simp

/-- For a nonzero period, if `F` maps the horizontal line at height `y` into itself, the induced
homeomorphism of the strip quotient maps the image `{z | z.2 = y}` of that line onto itself. -/
theorem image_annulusHomeomorphOfLift_of_mapsTo_line (hℓ : ℓ ≠ 0)
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) {y : Y}
    (hy : ∀ x : ℝ, (F (x, y)).2 = y) :
    F.annulusHomeomorphOfLift hF '' {z | z.2 = y} = {z | z.2 = y} := by
  ext ⟨θ, y'⟩
  induction θ using QuotientAddGroup.induction_on with | H x => ?_
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨θ', y''⟩, rfl, hz⟩
    induction θ' using QuotientAddGroup.induction_on with | H x' => ?_
    rw [annulusHomeomorphOfLift_coe] at hz
    rw [← (Prod.mk.inj hz).2]
    exact hy x'
  · rintro rfl
    refine ⟨(F.annulusHomeomorphOfLift hF).symm ((x : AddCircle ℓ), y'), ?_, by simp⟩
    rw [annulusHomeomorphOfLift_symm_coe]
    exact snd_symm_apply_of_mapsTo_line hℓ hF hy x

/-- For a nonzero period, if at most one height `y` satisfies `p y` and `F` maps the horizontal
lines at such heights into themselves, the induced homeomorphism of the strip quotient maps the
set of points at such heights onto itself. -/
theorem image_annulusHomeomorphOfLift_setOf_of_subsingleton (hℓ : ℓ ≠ 0)
    (hF : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) {p : Y → Prop}
    (hp : ∀ y y', p y → p y' → y = y') (hy : ∀ x y, p y → p (F (x, y)).2) :
    F.annulusHomeomorphOfLift hF '' {z | p z.2} = {z | p z.2} := by
  by_cases h : ∃ y, p y
  · obtain ⟨y, hy₀⟩ := h
    have hs : {z : AddCircle ℓ × Y | p z.2} = {z | z.2 = y} :=
      Set.ext fun z ↦ ⟨fun hz ↦ hp _ _ hz hy₀, fun hz ↦ by
        simp only [Set.mem_ofPred_eq] at hz ⊢
        exact hz ▸ hy₀⟩
    rw [hs]
    exact image_annulusHomeomorphOfLift_of_mapsTo_line hℓ hF fun x ↦ hp _ _ (hy x y hy₀) hy₀
  · have hs : {z : AddCircle ℓ × Y | p z.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ h ⟨z.2, hz⟩
    simp [hs]

end Homeomorph
