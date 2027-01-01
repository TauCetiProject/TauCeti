/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Subpath
public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Category.TopPair.Quotient
public import TauCeti.Topology.Homotopy.Quotient

/-!
# The reduced suspension

The **reduced suspension** of a pointed space `(X, x₀)` is the quotient

`ΣX = (X × I) / (X × ∂I ∪ {x₀} × I)`

of the cylinder on `X` in which both ends and the segment over the basepoint are collapsed to a
single basepoint (`TauCeti.ReducedSuspension`). It is the pointed quotient
`TopPair.ordinaryPairQuotient` of the pair `(X × I, X × ∂I ∪ {x₀} × I)`, so it carries the
quotient topology of the cylinder, with no compact-generation correction, and its basepoint is the
image of the collapsed locus. Write `[x, s]` for the image of `(x, s)`
(`TauCeti.ReducedSuspension.mk`).

* Two points of the cylinder have the same image exactly when they are equal or both collapsed
  (`TauCeti.ReducedSuspension.mk_eq_mk_iff`), and the projection is a quotient map
  (`TauCeti.ReducedSuspension.isQuotientMap_mk`).
* A continuous map out of the cylinder that is constant on the collapsed locus descends to the
  reduced suspension (`TauCeti.ReducedSuspension.lift`), uniquely
  (`TauCeti.ReducedSuspension.continuousMap_ext`). In particular a based map `f : X → Y` induces
  the based map `Σf : [x, s] ↦ [f x, s]` (`TauCeti.ReducedSuspension.map`), functorially, and a
  based homeomorphism induces a homeomorphism (`TauCeti.ReducedSuspension.congr`).
* A homotopy `F` of based maps relative to the basepoint suspends to the homotopy
  `(t, [x, s]) ↦ [F (t, x), s]` relative to the basepoint
  (`ContinuousMap.HomotopyRel.reducedSuspensionMap`), so pointed-homotopic maps have
  pointed-homotopic suspensions (`ContinuousMap.HomotopicRel.reducedSuspensionMap`).
* The **reversal** `[x, s] ↦ [x, 1 - s]` (`TauCeti.ReducedSuspension.reverse`) is an involution
  commuting with suspended maps. It carries the sign of the cofiber sequence of a based map.
* Maps `ΣX → ΣY` of the form `[x, s] ↦ [g x, r s]` are homotopic relative to the basepoint
  whenever their reparametrizations `r` of the meridians are joined by a homotopy keeping the ends
  of the interval in `{0, 1}` (`TauCeti.ReducedSuspension.homotopicRel_of_reparam`).
* The identity is a homeomorphism onto the pointed quotient of the pair
  (`TauCeti.ReducedSuspension.homeomorphOrdinaryPairQuotient`), through which the results on
  pointed quotients of pairs apply to the reduced suspension.
* The **meridian** through `x` is the loop `s ↦ [x, s]` at the basepoint
  (`TauCeti.ReducedSuspension.meridian`). It depends continuously on `x`, and the meridian through
  the basepoint is the constant loop. As a based map `X → Ω(ΣX)` it is the unit of the
  suspension–loop adjunction. In the other direction, a based map `φ : X → Ω(Y, y)` has the adjoint
  `ΣX → Y`, `[x, s] ↦ φ x s` (`TauCeti.ReducedSuspension.ofLoop`), and homotopic based maps have
  homotopic adjoints (`ContinuousMap.HomotopicRel.reducedSuspensionOfLoop`). Normalized to the
  unit interval, the James map sends the letter `x` to the meridian through `x`
  (`TauCeti.JamesReducedProduct.toPath_jamesMap_letter`).
* Every point `[x, s]` lies on the meridian through `x`, so the reduced suspension of any pointed
  space is path connected.
* The reduced suspension of a Hausdorff space is Hausdorff
  (`TauCeti.ReducedSuspension.instT2Space`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (suspension) and
  Section 4.3 (the reduced suspension and the suspension–loop adjunction).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter III.
-/

public section

noncomputable section

open scoped unitInterval
open Topology

universe u v w

namespace TauCeti

variable (X : Type u) [TopologicalSpace X] (x₀ : X)

omit [TopologicalSpace X] in
/-- The part `X × ∂I ∪ {x₀} × I` of the cylinder `X × I` that the reduced suspension collapses to
its basepoint. -/
def reducedSuspensionLocus : Set (X × I) :=
  {p | p.1 = x₀ ∨ p.2 = 0 ∨ p.2 = 1}

/-- The topological pair `(X × I, X × ∂I ∪ {x₀} × I)` whose pointed quotient is the reduced
suspension. -/
abbrev reducedSuspensionPair : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (X × I)) (reducedSuspensionLocus X x₀)

/-- The **reduced suspension** `ΣX = (X × I) / (X × ∂I ∪ {x₀} × I)` of a pointed space `(X, x₀)`:
the pointed quotient of the cylinder `X × I` collapsing both ends and the segment over the
basepoint to a single point, with the quotient topology. -/
def ReducedSuspension : Type u :=
  (reducedSuspensionPair X x₀).ordinaryPairQuotient

instance : TopologicalSpace (ReducedSuspension X x₀) :=
  inferInstanceAs (TopologicalSpace (reducedSuspensionPair X x₀).ordinaryPairQuotient)

variable {X x₀}

omit [TopologicalSpace X] in
@[simp]
theorem mem_reducedSuspensionLocus {p : X × I} :
    p ∈ reducedSuspensionLocus X x₀ ↔ p.1 = x₀ ∨ p.2 = 0 ∨ p.2 = 1 :=
  Iff.rfl

omit [TopologicalSpace X] in
/-- A map `f` sending `x₀` to `y₀`, applied to the first coordinate, carries the collapsed locus of
the cylinder on `X` into the collapsed locus of the cylinder on `Y`. -/
theorem map_fst_mem_reducedSuspensionLocus {Y : Type v} {y₀ : Y} {f : X → Y} (hf : f x₀ = y₀)
    {p : X × I} (hp : p ∈ reducedSuspensionLocus X x₀) :
    (f p.1, p.2) ∈ reducedSuspensionLocus Y y₀ := by
  rcases hp with h | h | h
  · exact Or.inl ((congrArg f h).trans hf)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The collapsed locus `X × ∂I ∪ {x₀} × I` of the cylinder is closed. -/
theorem isClosed_reducedSuspensionLocus [T1Space X] : IsClosed (reducedSuspensionLocus X x₀) := by
  simp only [reducedSuspensionLocus, Set.ofPred_or]
  exact (isClosed_singleton.preimage continuous_fst).union
    ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_snd continuous_const))

namespace ReducedSuspension

/-- The projection `X × I → ΣX`, `(x, s) ↦ [x, s]`. -/
def mk : C(X × I, ReducedSuspension X x₀) :=
  (reducedSuspensionPair X x₀).ordinaryPairQuotientπ.hom

/-- The basepoint of the reduced suspension, the image of the collapsed locus. -/
def basepoint : ReducedSuspension X x₀ :=
  (reducedSuspensionPair X x₀).ordinaryPairQuotientBasepoint

instance : Inhabited (ReducedSuspension X x₀) :=
  ⟨basepoint⟩

variable (X x₀) in
/-- The reduced suspension is the pointed quotient of the pair `(X × I, X × ∂I ∪ {x₀} × I)`,
through the identity map. This identifies `[x, s]` with the collapse of `(x, s)` and the basepoint
with the collapsed point (`TauCeti.ReducedSuspension.homeomorphOrdinaryPairQuotient_mk`,
`TauCeti.ReducedSuspension.homeomorphOrdinaryPairQuotient_basepoint`), so that the results on
pointed quotients of pairs apply to the reduced suspension. -/
def homeomorphOrdinaryPairQuotient :
    ReducedSuspension X x₀ ≃ₜ (reducedSuspensionPair X x₀).ordinaryPairQuotient :=
  .refl _

@[simp]
theorem homeomorphOrdinaryPairQuotient_mk (p : X × I) :
    homeomorphOrdinaryPairQuotient X x₀ (mk p) =
      (reducedSuspensionPair X x₀).ordinaryPairQuotientπ p :=
  (rfl)

@[simp]
theorem homeomorphOrdinaryPairQuotient_basepoint :
    homeomorphOrdinaryPairQuotient X x₀ basepoint =
      (reducedSuspensionPair X x₀).ordinaryPairQuotientBasepoint :=
  (rfl)

/-- Exactly the collapsed locus is sent to the basepoint. -/
theorem mk_eq_basepoint_iff {p : X × I} :
    (mk p : ReducedSuspension X x₀) = basepoint ↔ p ∈ reducedSuspensionLocus X x₀ :=
  ((reducedSuspensionPair X x₀).ordinaryPairQuotientπ_eq_basepoint_iff p).trans
    (by rw [TopPair.range_ofSubset_map])

theorem mk_eq_basepoint {p : X × I} (hp : p ∈ reducedSuspensionLocus X x₀) :
    (mk p : ReducedSuspension X x₀) = basepoint :=
  mk_eq_basepoint_iff.2 hp

@[simp]
theorem mk_basepoint (s : I) : (mk (x₀, s) : ReducedSuspension X x₀) = basepoint :=
  mk_eq_basepoint (Or.inl rfl)

@[simp]
theorem mk_zero (x : X) : (mk (x, 0) : ReducedSuspension X x₀) = basepoint :=
  mk_eq_basepoint (Or.inr (Or.inl rfl))

@[simp]
theorem mk_one (x : X) : (mk (x, 1) : ReducedSuspension X x₀) = basepoint :=
  mk_eq_basepoint (Or.inr (Or.inr rfl))

/-- Two points of the cylinder have the same image in the reduced suspension exactly when they are
equal or both lie in the collapsed locus. -/
theorem mk_eq_mk_iff {p q : X × I} :
    (mk p : ReducedSuspension X x₀) = mk q ↔
      p = q ∨ p ∈ reducedSuspensionLocus X x₀ ∧ q ∈ reducedSuspensionLocus X x₀ := by
  refine ((reducedSuspensionPair X x₀).ordinaryPairQuotientπ_eq_iff p q).trans ?_
  rw [TopPair.range_ofSubset_map]

theorem mk_surjective : Function.Surjective (mk : X × I → ReducedSuspension X x₀) := by
  intro z
  obtain ⟨p, hp⟩ | rfl :=
    (reducedSuspensionPair X x₀).exists_ordinaryPairQuotientπ_or_eq_basepoint z
  · exact ⟨p, hp⟩
  · exact ⟨(x₀, 0), mk_basepoint 0⟩

/-- A map out of the reduced suspension is continuous exactly when its composite with the
projection from the cylinder is. -/
theorem continuous_iff {Y : Type v} [TopologicalSpace Y] {f : ReducedSuspension X x₀ → Y} :
    Continuous f ↔ Continuous (f ∘ mk) :=
  (reducedSuspensionPair X x₀).continuous_ordinaryPairQuotient_iff f

/-- The projection from the cylinder onto the reduced suspension is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk : X × I → ReducedSuspension X x₀) :=
  ⟨.of_isOpen_preimage_iff_isOpen fun s ↦ by
    rw [isOpen_iff_continuous_mem, isOpen_iff_continuous_mem]
    exact continuous_iff.symm, mk_surjective⟩

/-- Continuous maps out of the reduced suspension are determined by their composites with the
projection from the cylinder. -/
@[ext]
theorem continuousMap_ext {Y : Type v} [TopologicalSpace Y] {f g : C(ReducedSuspension X x₀, Y)}
    (h : ∀ p, f (mk p) = g (mk p)) : f = g :=
  ContinuousMap.ext fun z ↦ by
    obtain ⟨p, rfl⟩ := mk_surjective z
    exact h p

section Lift

variable {Y : Type v} [TopologicalSpace Y]

/-- The **universal property** of the reduced suspension: a continuous map `f` out of the
cylinder `X × I` sending the collapsed locus to a point `y` descends to the continuous map
`[x, s] ↦ f (x, s)` out of the reduced suspension, which sends the basepoint to `y`. It is the
only such map (`TauCeti.ReducedSuspension.continuousMap_ext`). -/
def lift (f : C(X × I, Y)) (y : Y) (hf : ∀ p ∈ reducedSuspensionLocus X x₀, f p = y) :
    C(ReducedSuspension X x₀, Y) :=
  isQuotientMap_mk.lift f fun p q hpq ↦ by
    obtain rfl | ⟨hp, hq⟩ := mk_eq_mk_iff.1 hpq
    · rfl
    · rw [hf p hp, hf q hq]

@[simp]
theorem lift_comp_mk (f : C(X × I, Y)) (y : Y)
    (hf : ∀ p ∈ reducedSuspensionLocus X x₀, f p = y) : (lift f y hf).comp mk = f :=
  isQuotientMap_mk.lift_comp f _

@[simp]
theorem lift_mk (f : C(X × I, Y)) (y : Y) (hf : ∀ p ∈ reducedSuspensionLocus X x₀, f p = y)
    (p : X × I) : lift f y hf (mk p) = f p :=
  DFunLike.congr_fun (lift_comp_mk f y hf) p

@[simp]
theorem lift_basepoint (f : C(X × I, Y)) (y : Y)
    (hf : ∀ p ∈ reducedSuspensionLocus X x₀, f p = y) : lift f y hf basepoint = y := by
  rw [← mk_basepoint (x₀ := x₀) 0, lift_mk, hf _ (Or.inl rfl)]

end Lift

/-! ### Separation -/

section Separation

variable [T2Space X]

/-- A point `[p]` of the reduced suspension of a Hausdorff space, with `p` off the collapsed locus,
and every other point `[q]` have disjoint neighbourhoods: the images of disjoint open subsets of the
cylinder, one containing `p` and the other containing both the locus and `q`. -/
private theorem separatedNhds_mk {p q : X × I} (hp : p ∉ reducedSuspensionLocus X x₀)
    (hpq : p ≠ q) :
    SeparatedNhds {(mk p : ReducedSuspension X x₀)} {mk q} := by
  simp only [mem_reducedSuspensionLocus, not_or] at hp
  -- Separate `p` from `{x₀} × I` and from `X × {0, 1}` in the two factors of the cylinder.
  have h₁ : SeparatedNhds {p} (Prod.fst ⁻¹' {x₀}) :=
    ((SeparatedNhds.of_finite (Set.finite_singleton p.1) (Set.finite_singleton x₀)
      (by simpa using hp.1)).preimage continuous_fst).mono (by simp) subset_rfl
  have h₂ : SeparatedNhds {p} (Prod.snd ⁻¹' {0, 1}) :=
    ((SeparatedNhds.of_finite (Set.finite_singleton p.2) (Set.toFinite {0, 1})
      (by simpa using hp.2)).preimage continuous_snd).mono (by simp) subset_rfl
  have h₃ : SeparatedNhds {p} {q} :=
    .of_finite (Set.finite_singleton p) (Set.finite_singleton q) (by simpa using hpq)
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := (h₁.union_right h₂).union_right h₃
  have hLV : reducedSuspensionLocus X x₀ ⊆ V := fun z hz ↦
    hqV (.inl (by simpa using mem_reducedSuspensionLocus.1 hz))
  have hUL {z} (hz : z ∈ U) : z ∉ reducedSuspensionLocus X x₀ :=
    fun h ↦ Set.disjoint_left.1 hUV hz (hLV h)
  -- Both open sets are unions of fibres of the projection, so their images are open.
  have hU' : mk (x₀ := x₀) ⁻¹' (mk '' U) = U :=
    (Set.subset_preimage_image _ _).antisymm' fun z ⟨w, hw, hwz⟩ ↦
      (mk_eq_mk_iff.1 hwz).elim (· ▸ hw) fun h ↦ absurd h.1 (hUL hw)
  have hV' : mk (x₀ := x₀) ⁻¹' (mk '' V) = V :=
    (Set.subset_preimage_image _ _).antisymm' fun z ⟨w, hw, hwz⟩ ↦
      (mk_eq_mk_iff.1 hwz).elim (· ▸ hw) fun h ↦ hLV h.2
  refine ⟨mk '' U, mk '' V, isQuotientMap_mk.isOpen_preimage.1 (hU'.symm ▸ hU),
    isQuotientMap_mk.isOpen_preimage.1 (hV'.symm ▸ hV),
    Set.singleton_subset_iff.2 ⟨p, hpU rfl, rfl⟩,
    Set.singleton_subset_iff.2 ⟨q, hqV (.inr rfl), rfl⟩, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hzV
  exact Set.disjoint_left.1 hUV hz (hV'.subset hzV)

/-- The reduced suspension of a Hausdorff space is Hausdorff. -/
instance instT2Space : T2Space (ReducedSuspension X x₀) := by
  refine t2Space_iff_disjoint_nhds.2 fun a b hab ↦ ?_
  obtain ⟨p, rfl⟩ := mk_surjective a
  obtain ⟨q, rfl⟩ := mk_surjective b
  have hpq : p ≠ q := fun h ↦ hab (congrArg mk h)
  rw [← nhdsSet_singleton, ← nhdsSet_singleton, ← separatedNhds_iff_disjoint]
  by_cases hp : p ∈ reducedSuspensionLocus X x₀
  · -- Not both points lie in the collapsed locus, which is sent to the basepoint.
    have hq : q ∉ reducedSuspensionLocus X x₀ := fun hq ↦ hab (mk_eq_mk_iff.2 (.inr ⟨hp, hq⟩))
    exact (separatedNhds_mk hq hpq.symm).symm
  · exact separatedNhds_mk hp hpq

end Separation

/-! ### Functoriality -/

section Map

variable {Y : Type v} [TopologicalSpace Y] {y₀ : Y} {Z : Type w} [TopologicalSpace Z] {z₀ : Z}

/-- The based map `Σf : ΣX → ΣY`, `[x, s] ↦ [f x, s]`, induced by a based map `f : X → Y`. -/
def map (f : C(X, Y)) (hf : f x₀ = y₀) : C(ReducedSuspension X x₀, ReducedSuspension Y y₀) :=
  lift (mk.comp (f.prodMap (.id I))) basepoint fun _ hp ↦
    mk_eq_basepoint (map_fst_mem_reducedSuspensionLocus hf hp)

@[simp]
theorem map_mk (f : C(X, Y)) (hf : f x₀ = y₀) (p : X × I) :
    map f hf (mk p) = mk (f p.1, p.2) :=
  lift_mk _ _ _ p

@[simp]
theorem map_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) :
    map f hf (basepoint : ReducedSuspension X x₀) = basepoint :=
  lift_basepoint _ _ _

@[simp]
theorem map_id : map (.id X) rfl = .id (ReducedSuspension X x₀) :=
  continuousMap_ext fun _ ↦ map_mk _ _ _

theorem map_comp (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀) :
    map (g.comp f) ((congrArg g hf).trans hg) = (map g hg).comp (map f hf) :=
  continuousMap_ext fun p ↦ by simp

/-- The homeomorphism `ΣX ≃ₜ ΣY`, `[x, s] ↦ [e x, s]`, induced by a based homeomorphism
`e : X ≃ₜ Y`. -/
def congr (e : X ≃ₜ Y) (he : e x₀ = y₀) :
    ReducedSuspension X x₀ ≃ₜ ReducedSuspension Y y₀ where
  toFun := map ⟨e, e.continuous⟩ he
  invFun := map ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.2 he.symm)
  left_inv z := by
    obtain ⟨p, rfl⟩ := mk_surjective z
    simp
  right_inv z := by
    obtain ⟨p, rfl⟩ := mk_surjective z
    simp
  continuous_toFun := (map _ _).continuous
  continuous_invFun := (map _ _).continuous

@[simp]
theorem congr_mk (e : X ≃ₜ Y) (he : e x₀ = y₀) (p : X × I) :
    congr e he (mk p) = mk (e p.1, p.2) :=
  map_mk ⟨e, e.continuous⟩ he p

@[simp]
theorem congr_symm (e : X ≃ₜ Y) (he : e x₀ = y₀) :
    (congr e he).symm = congr e.symm (e.symm_apply_eq.2 he.symm) :=
  (rfl)

@[simp]
theorem congr_basepoint (e : X ≃ₜ Y) (he : e x₀ = y₀) :
    congr e he (basepoint : ReducedSuspension X x₀) = basepoint :=
  map_basepoint ⟨e, e.continuous⟩ he

end Map

/-! ### Reversing the suspension coordinate -/

/-- The **reversal** `[x, s] ↦ [x, 1 - s]` of the reduced suspension, which runs every meridian
backwards. -/
def reverse : C(ReducedSuspension X x₀, ReducedSuspension X x₀) :=
  lift (mk.comp ((ContinuousMap.id X).prodMap ⟨σ, unitInterval.continuous_symm⟩)) basepoint
    fun p hp ↦ mk_eq_basepoint <| by
      rcases hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (by simp [h]))
      · exact Or.inr (Or.inl (by simp [h]))

@[simp]
theorem reverse_mk (p : X × I) : reverse (mk p : ReducedSuspension X x₀) = mk (p.1, σ p.2) :=
  lift_mk _ _ _ p

@[simp]
theorem reverse_basepoint : reverse (basepoint : ReducedSuspension X x₀) = basepoint :=
  lift_basepoint _ _ _

@[simp]
theorem reverse_reverse (z : ReducedSuspension X x₀) : reverse (reverse z) = z := by
  obtain ⟨p, rfl⟩ := mk_surjective z
  simp

/-- Suspended maps commute with the reversal. -/
theorem map_comp_reverse {Y : Type v} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y))
    (hf : f x₀ = y₀) : (map f hf).comp reverse = reverse.comp (map f hf) :=
  continuousMap_ext fun p ↦ by simp

/-! ### Meridians -/

/-- The **meridian** through a point `x`: the loop `s ↦ [x, s]` at the basepoint of the reduced
suspension. It depends continuously on `x`, so it is a map `X → Ω(ΣX)`; this is the unit of the
suspension–loop adjunction. -/
def meridian : C(X, Path (basepoint : ReducedSuspension X x₀) basepoint) where
  toFun x :=
    { toContinuousMap := mk.comp ((ContinuousMap.const I x).prodMk (.id I))
      source' := mk_zero x
      target' := mk_one x }
  continuous_toFun := Path.continuous_uncurry_iff.1 mk.continuous

@[simp]
theorem meridian_apply (x : X) (s : I) :
    (meridian x : Path (basepoint : ReducedSuspension X x₀) basepoint) s = mk (x, s) :=
  (rfl)

/-- The meridian through the basepoint is the constant loop. -/
@[simp]
theorem meridian_basepoint :
    (meridian x₀ : Path (basepoint : ReducedSuspension X x₀) basepoint) = .refl basepoint :=
  Path.ext <| funext fun s ↦ mk_basepoint s

/-- The meridians are natural in based maps: the meridian through `f x` is the image under `Σf` of
the meridian through `x`. -/
theorem meridian_map {Y : Type v} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (x : X) :
    (meridian (f x) : Path (basepoint : ReducedSuspension Y y₀) basepoint) =
      ((meridian x).map (map f hf).continuous).cast (map_basepoint f hf).symm
        (map_basepoint f hf).symm :=
  Path.ext <| funext fun s ↦ by simp

section OfLoop

variable {Y : Type v} [TopologicalSpace Y] {y : Y}

/-- The **adjoint of a based family of loops**: a continuous map `φ : X → Ω(Y, y)` sending the
basepoint to the constant loop corresponds to the continuous map `ΣX → Y`, `[x, s] ↦ φ x s`. -/
def ofLoop (φ : C(X, Path y y)) (hφ : φ x₀ = .refl y) : C(ReducedSuspension X x₀, Y) :=
  lift ⟨fun p ↦ φ p.1 p.2, Path.continuous_uncurry_iff.2 φ.continuous⟩ y <| by
    rintro ⟨x, s⟩ (h | h | h) <;> simp_all

@[simp]
theorem ofLoop_mk (φ : C(X, Path y y)) (hφ : φ x₀ = .refl y) (p : X × I) :
    ofLoop φ hφ (mk p) = φ p.1 p.2 :=
  lift_mk _ _ _ p

@[simp]
theorem ofLoop_basepoint (φ : C(X, Path y y)) (hφ : φ x₀ = .refl y) :
    ofLoop φ hφ basepoint = y :=
  lift_basepoint _ _ _

/-- The adjoint of the meridians is the identity of the reduced suspension. -/
@[simp]
theorem ofLoop_meridian :
    ofLoop (meridian : C(X, Path (basepoint : ReducedSuspension X x₀) basepoint))
      meridian_basepoint = .id _ :=
  continuousMap_ext fun p ↦ by simp

/-- The adjoint is natural in the target: for `f : Y → Z`, the composite `f ∘ ofLoop φ` is the
adjoint of the loops `f ∘ φ x`. For the meridians this shows that every continuous map out of `ΣX`
is an adjoint. -/
theorem comp_ofLoop {Z : Type w} [TopologicalSpace Z] (f : C(Y, Z)) (φ : C(X, Path y y))
    (hφ : φ x₀ = .refl y) :
    f.comp (ofLoop φ hφ) =
      ofLoop ⟨fun x ↦ (φ x).map f.continuous, Path.continuous_uncurry_iff.1 <|
        f.continuous.comp (Path.continuous_uncurry_iff.2 φ.continuous)⟩
        (by ext; simp [hφ]) :=
  continuousMap_ext fun p ↦ by simp

/-- The adjoint is natural in the source. -/
theorem ofLoop_comp_map {Z : Type w} [TopologicalSpace Z] {z₀ : Z} (φ : C(X, Path y y))
    (hφ : φ x₀ = .refl y) (f : C(Z, X)) (hf : f z₀ = x₀) :
    (ofLoop φ hφ).comp (map f hf) =
      ofLoop (φ.comp f) (by rw [ContinuousMap.comp_apply, hf, hφ]) :=
  continuousMap_ext fun p ↦ by simp

end OfLoop

/-- The reduced suspension of any pointed space is path connected: every point `[x, s]` is joined
to the basepoint along the meridian through `x`. -/
instance : PathConnectedSpace (ReducedSuspension X x₀) := by
  refine pathConnectedSpace_iff_eq.2 ⟨basepoint, Set.eq_univ_of_forall fun z ↦ ?_⟩
  obtain ⟨⟨x, s⟩, rfl⟩ := mk_surjective z
  exact ⟨((meridian x).subpath 0 s).cast (meridian x).source.symm rfl⟩

end ReducedSuspension

end TauCeti

namespace ContinuousMap

open TauCeti TauCeti.ReducedSuspension

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
  {f₀ f₁ : C(X, Y)}

/-- **The suspension of a pointed homotopy.** A homotopy `F` between based maps `f₀ f₁ : X → Y`
relative to the basepoint `x₀` suspends to the homotopy `(t, [x, s]) ↦ [F (t, x), s]` between
`Σf₀` and `Σf₁`, relative to the basepoint of `ΣX`. -/
def HomotopyRel.reducedSuspensionMap (F : f₀.HomotopyRel f₁ {x₀}) (h₀ : f₀ x₀ = y₀)
    (h₁ : f₁ x₀ = y₀) :
    (map f₀ h₀).HomotopyRel (map f₁ h₁) {(basepoint : ReducedSuspension X x₀)} where
  -- The homotopy `(t, (x, s)) ↦ [F (t, x), s]` of the cylinder is constant on the fibres of the
  -- projection to `ΣX`, so it descends along that quotient map.
  toHomotopy := isQuotientMap_mk.liftHomotopy (f₀ := (map f₀ h₀).comp ReducedSuspension.mk)
    (f₁ := (map f₁ h₁).comp ReducedSuspension.mk)
    { toFun q := ReducedSuspension.mk (F (q.1, q.2.1), q.2.2)
      map_zero_left p := by simp
      map_one_left p := by simp }
    (fun t p q hpq ↦ by
      obtain rfl | ⟨hp, hq⟩ := mk_eq_mk_iff.1 hpq
      · rfl
      · -- Both points are collapsed, and so are their images under `F` at time `t`.
        have hFt : F (t, x₀) = y₀ := (F.eq_fst t rfl).trans h₀
        exact (mk_eq_basepoint (map_fst_mem_reducedSuspensionLocus (f := F.curry t) hFt hp)).trans
          (mk_eq_basepoint (map_fst_mem_reducedSuspensionLocus (f := F.curry t) hFt hq)).symm)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  prop' t z hz := by
    -- The basepoint of `ΣX` is `[x₀, 0]`, where the descended homotopy is `[F (t, x₀), 0]`.
    rw [Set.mem_singleton_iff.1 hz, map_basepoint, ← mk_basepoint (x₀ := x₀) 0]
    exact (Topology.IsQuotientMap.liftHomotopy_apply _ _ _ _ _ t (x₀, 0)).trans (mk_zero _)

@[simp]
theorem HomotopyRel.reducedSuspensionMap_apply_mk (F : f₀.HomotopyRel f₁ {x₀}) (h₀ : f₀ x₀ = y₀)
    (h₁ : f₁ x₀ = y₀) (t : I) (p : X × I) :
    F.reducedSuspensionMap h₀ h₁ (t, ReducedSuspension.mk p) =
      ReducedSuspension.mk (F (t, p.1), p.2) := by
  rw [← HomotopyWith.coe_toHomotopy (F.reducedSuspensionMap h₀ h₁)]
  exact Topology.IsQuotientMap.liftHomotopy_apply _ _ _ _ _ t p

/-- **Pointed-homotopic maps have pointed-homotopic suspensions.** If the based maps
`f₀ f₁ : X → Y` are homotopic relative to the basepoint, then so are `Σf₀` and `Σf₁`. -/
theorem HomotopicRel.reducedSuspensionMap (h : f₀.HomotopicRel f₁ {x₀}) (h₀ : f₀ x₀ = y₀)
    (h₁ : f₁ x₀ = y₀) :
    (map f₀ h₀).HomotopicRel (map f₁ h₁) {(basepoint : ReducedSuspension X x₀)} :=
  h.map fun F ↦ F.reducedSuspensionMap h₀ h₁

/-- **Adjoints of homotopic families of loops are homotopic**, relative to the basepoint: a homotopy
`F` between based maps `φ₀ φ₁ : X → Ω(Y, y)` relative to the basepoint gives the homotopy
`(t, [x, s]) ↦ F (t, x) s`. -/
theorem HomotopicRel.reducedSuspensionOfLoop {y : Y} {φ₀ φ₁ : C(X, Path y y)}
    (h : φ₀.HomotopicRel φ₁ {x₀}) (h₀ : φ₀ x₀ = .refl y) (h₁ : φ₁ x₀ = .refl y) :
    (ofLoop φ₀ h₀).HomotopicRel (ofLoop φ₁ h₁) {(basepoint : ReducedSuspension X x₀)} := by
  -- The adjoint of `φ` is `Σφ` followed by the evaluation `Σ(Ω(Y, y)) → Y`, the adjoint of `id`.
  have hφ {φ : C(X, Path y y)} (h : φ x₀ = .refl y) :
      (ofLoop (.id (Path y y)) (ContinuousMap.id_apply _)).comp (map φ h) = ofLoop φ h :=
    ofLoop_comp_map _ _ φ h
  rw [← hφ h₀, ← hφ h₁]
  exact (h.reducedSuspensionMap h₀ h₁).comp_continuousMap _

end ContinuousMap

namespace TauCeti.ReducedSuspension

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {Y : Type v} [TopologicalSpace Y] {y₀ : Y}

/-- **Reparametrizing meridians.** Let `g : X → Y` be a map, and let `r` be a family of self-maps of
the interval sending both ends into `{0, 1}`. Maps `ΣX → ΣY` given by `[x, s] ↦ [g x, r (0, s)]` and
`[x, s] ↦ [g x, r (1, s)]` are homotopic relative to the basepoint: through
`[x, s] ↦ [g x, r (t, s)]` if `g x₀ = y₀`, while otherwise both maps are constant. -/
theorem homotopicRel_of_reparam (g : C(X, Y)) (r : C(I × I, I))
    (h0 : ∀ t, r (t, 0) = 0 ∨ r (t, 0) = 1) (h1 : ∀ t, r (t, 1) = 0 ∨ r (t, 1) = 1)
    {k₀ k₁ : C(ReducedSuspension X x₀, ReducedSuspension Y y₀)}
    (hk₀ : ∀ p, k₀ (mk p) = mk (g p.1, r (0, p.2)))
    (hk₁ : ∀ p, k₁ (mk p) = mk (g p.1, r (1, p.2))) :
    k₀.HomotopicRel k₁ {basepoint} := by
  by_cases hg : g x₀ = y₀
  swap
  · -- The maps are constant on `{x₀} × I`, so `r (0, ·)` and `r (1, ·)` take values in `{0, 1}`.
    have hconst {i : I} {k : C(ReducedSuspension X x₀, ReducedSuspension Y y₀)}
        (hk : ∀ p, k (mk p) = mk (g p.1, r (i, p.2))) (z) : k z = basepoint := by
      have hb : k basepoint = basepoint := by
        rw [← mk_basepoint (x₀ := x₀) 0, hk]
        exact mk_eq_basepoint (Or.inr (h0 i))
      obtain ⟨p, rfl⟩ := mk_surjective z
      have h := hk (x₀, p.2)
      rw [mk_basepoint, hb] at h
      rw [hk]
      exact mk_eq_basepoint
        (Or.inr ((mem_reducedSuspensionLocus.1 (mk_eq_basepoint_iff.1 h.symm)).resolve_left hg))
    rw [show k₀ = k₁ from ContinuousMap.ext fun z ↦ (hconst hk₀ z).trans (hconst hk₁ z).symm]
    exact .refl _
  have hlocus (t : I) (p : X × I) (hp : p ∈ reducedSuspensionLocus X x₀) :
      (g p.1, r (t, p.2)) ∈ reducedSuspensionLocus Y y₀ := by
    rcases hp with h | h | h
    · exact Or.inl (h ▸ hg)
    · exact Or.inr (h ▸ h0 t)
    · exact Or.inr (h ▸ h1 t)
  let F : (k₀.comp mk).Homotopy (k₁.comp mk) :=
    { toFun q := mk (g q.2.1, r (q.1, q.2.2))
      map_zero_left p := (hk₀ p).symm
      map_one_left p := (hk₁ p).symm }
  have hF (t : I) (p q : X × I) (hpq : (mk p : ReducedSuspension X x₀) = mk q) :
      F (t, p) = F (t, q) := by
    obtain rfl | ⟨hp, hq⟩ := mk_eq_mk_iff.1 hpq
    · rfl
    · exact (mk_eq_basepoint (hlocus t p hp)).trans (mk_eq_basepoint (hlocus t q hq)).symm
  refine ⟨⟨isQuotientMap_mk.liftHomotopy F hF (fun _ ↦ rfl) (fun _ ↦ rfl), fun t z hz ↦ ?_⟩⟩
  -- The basepoint of `ΣX` is `[x₀, 0]`, which the homotopy keeps at the basepoint of `ΣY`.
  rw [Set.mem_singleton_iff.1 hz, ← mk_basepoint (x₀ := x₀) 0, hk₀]
  exact (Topology.IsQuotientMap.liftHomotopy_apply _ _ _ _ _ t (x₀, 0)).trans
    ((mk_eq_basepoint (hlocus t _ (Or.inl rfl))).trans
      (mk_eq_basepoint (hlocus 0 _ (Or.inl rfl))).symm)

end TauCeti.ReducedSuspension
