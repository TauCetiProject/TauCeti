/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homeomorph.SetCongr
public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
public import TauCeti.Topology.Homotopy.MappingPath.Lift

/-!
# Quasifibrations

A continuous map `p : E → B` is a **quasifibration** (`ContinuousMap.IsQuasifibration`) when, for
every point `b` of `B`, the inclusion `MappingPathFiber.ofFiber p b` of the fibre `p⁻¹(b)` into the
homotopy fibre of `p` over `b`, by constant paths, is a weak homotopy equivalence. Hurewicz and
Serre fibrations are quasifibrations. The converse fails: a quasifibration need not lift paths, and
its fibres are compared only up to weak homotopy equivalence. This is the notion that survives
gluing and passage to realisations of simplicial spaces, where lifting properties are lost.

A quasifibration may stop being one after pullback along a map `h : B' → B`, in particular after
restriction to a subspace of `B`. What decides is the comparison of the strict with the homotopy
pullback: if `p` is a quasifibration and the square

```
E' --α--> E
|         |
p'        p
v         v
B' --h--> B
```

is a pullback, then `p'` is a quasifibration if and only if the square is homotopy-cartesian
(`ContinuousMap.IsQuasifibration.isHomotopyCartesian_iff_isQuasifibration`,
`ContinuousMap.IsQuasifibration.isWeakHomotopyEquivalence_ofPullback_left_iff`). For a subspace
`U ⊆ B` over which `p` restricts to a quasifibration, a *distinguished* subspace in the terminology
of Dold and Thom, this says that `p⁻¹(U)` is the homotopy pullback of `E` along `U → B`.

## Main declarations

* `ContinuousMap.IsQuasifibration`: quasifibrations.
* `TauCeti.IsHurewiczFibration.isQuasifibration`,
  `TauCeti.TopCat.isQuasifibration_of_mem_serreFibrations`: Hurewicz and Serre fibrations are
  quasifibrations.
* `ContinuousMap.IsQuasifibration.isHomotopyCartesian_iff_forall_fiber`: a commutative square of
  quasifibrations is homotopy-cartesian exactly when it induces weak homotopy equivalences of
  fibres.
* `ContinuousMap.IsQuasifibration.isWeakHomotopyEquivalence_iff_forall_fiberMap`: a map between
  quasifibrations over the same base is a weak homotopy equivalence exactly when it is one on each
  fibre.
* `ContinuousMap.IsQuasifibration.isWeakHomotopyEquivalence_ofPullback_left_iff`,
  `ContinuousMap.IsQuasifibration.isHomotopyCartesian_restrictPreimage_iff`: pullbacks and
  restrictions of a quasifibration.
* `ContinuousMap.isQuasifibration_iff_of_contractibleSpace`: over a contractible base, a map is a
  quasifibration exactly when the inclusion of each fibre is a weak homotopy equivalence.

## References

* A. Dold and R. Thom, *Quasifaserungen und unendliche symmetrische Produkte*, Annals of
  Mathematics **67** (1958), 239–281.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.K.
* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Mathematics 341, Springer, 1973, §1.
-/

public section

open CategoryTheory TauCeti

universe u

namespace ContinuousMap

variable {E B E' B' : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E']
  [TopologicalSpace B'] {p : C(E, B)}

/-- A continuous map `p : E → B` is a **quasifibration** if for every `b : B` the inclusion of the
fibre `p⁻¹(b)` into the homotopy fibre of `p` over `b`, by constant paths, is a weak homotopy
equivalence. -/
def IsQuasifibration (p : C(E, B)) : Prop :=
  ∀ b : B, (MappingPathFiber.ofFiber p b).IsWeakHomotopyEquivalence

theorem isQuasifibration_iff :
    p.IsQuasifibration ↔ ∀ b : B, (MappingPathFiber.ofFiber p b).IsWeakHomotopyEquivalence :=
  Iff.rfl

/-- The homotopy fibre over `b` of a quasifibration has the homotopy type of its fibre: the
inclusion of the fibre by constant paths is a weak homotopy equivalence. -/
theorem IsQuasifibration.isWeakHomotopyEquivalence_ofFiber (hp : p.IsQuasifibration) (b : B) :
    (MappingPathFiber.ofFiber p b).IsWeakHomotopyEquivalence :=
  hp b

/-! ### Squares, and maps over a common base -/

section Square

variable {α : C(E', E)} {p' : C(E', B')} {h : C(B', B)}

/-- In a commutative square from `p'` to `p`, let `φ` be the map induced on the fibres over `b'`
and `h b'`. If the inclusion of the fibre of `p` over `h b'` into the homotopy fibre is a weak
homotopy equivalence, then the inclusion of the fibre of `p'` over `b'` followed by the map of
homotopy fibres is one if and only if `φ` is. -/
theorem isWeakHomotopyEquivalence_map_comp_ofFiber_iff (hcomm : p.comp α = h.comp p') {b' : B'}
    (hp : (MappingPathFiber.ofFiber p (h b')).IsWeakHomotopyEquivalence)
    {φ : C(p' ⁻¹' {b'}, p ⁻¹' {h b'})} (hφ : ∀ x, (φ x : E) = α x) :
    ((MappingPathFiber.map α h hcomm.symm rfl).comp
      (MappingPathFiber.ofFiber p' b')).IsWeakHomotopyEquivalence ↔
      φ.IsWeakHomotopyEquivalence := by
  have hsq : (MappingPathFiber.map α h hcomm.symm rfl).comp (MappingPathFiber.ofFiber p' b') =
      (MappingPathFiber.ofFiber p (h b')).comp φ := by
    ext x : 1
    rw [comp_apply, comp_apply, MappingPathFiber.map_ofFiber]
    exact congrArg _ (Subtype.ext (hφ x).symm)
  rw [hsq, hp.postcomp_iff]

/-- **Fibre criterion for homotopy-cartesian squares of quasifibrations.** A commutative square
between quasifibrations is homotopy-cartesian if and only if it induces a weak homotopy equivalence
`φ b' : p'⁻¹(b') → p⁻¹(h b')` of fibres for every `b'`. -/
theorem IsQuasifibration.isHomotopyCartesian_iff_forall_fiber (hp : p.IsQuasifibration)
    (hp' : p'.IsQuasifibration) (hcomm : p.comp α = h.comp p')
    {φ : ∀ b', C(p' ⁻¹' {b'}, p ⁻¹' {h b'})} (hφ : ∀ b' x, (φ b' x : E) = α x) :
    IsHomotopyCartesian hcomm ↔ ∀ b', (φ b').IsWeakHomotopyEquivalence := by
  rw [isHomotopyCartesian_iff_forall_mappingPathFiber]
  refine forall_congr' fun b' ↦ ?_
  rw [← isWeakHomotopyEquivalence_map_comp_ofFiber_iff hcomm (hp (h b')) (hφ b'),
    (hp' b').precomp_iff]

/-- **When a square with equivalent fibres is homotopy-cartesian.** Let a commutative square from
`p'` to a quasifibration `p` induce weak homotopy equivalences `φ b' : p'⁻¹(b') → p⁻¹(h b')` of
fibres, for instance a pullback square. It is homotopy-cartesian if and only if `p'` is a
quasifibration. -/
theorem IsQuasifibration.isHomotopyCartesian_iff_isQuasifibration (hp : p.IsQuasifibration)
    (hcomm : p.comp α = h.comp p') {φ : ∀ b', C(p' ⁻¹' {b'}, p ⁻¹' {h b'})}
    (hφ : ∀ b' x, (φ b' x : E) = α x) (hφw : ∀ b', (φ b').IsWeakHomotopyEquivalence) :
    IsHomotopyCartesian hcomm ↔ p'.IsQuasifibration := by
  refine ⟨fun hc b' ↦ ?_, fun hp' ↦
    (hp.isHomotopyCartesian_iff_forall_fiber hp' hcomm hφ).2 hφw⟩
  exact ((isHomotopyCartesian_iff_forall_mappingPathFiber hcomm).1 hc b').of_postcomp
    ((isWeakHomotopyEquivalence_map_comp_ofFiber_iff hcomm (hp (h b')) (hφ b')).2 (hφw b'))

end Square

/-- **Fibre criterion over a common base.** A map `f` between quasifibrations over `B` is a weak
homotopy equivalence if and only if it restricts to one on the fibres over every point. -/
theorem IsQuasifibration.isWeakHomotopyEquivalence_iff_forall_fiberMap {q : C(E', B)}
    (hp : p.IsQuasifibration) (hq : q.IsQuasifibration) {f : C(E, E')} (hf : q.comp f = p) :
    f.IsWeakHomotopyEquivalence ↔ ∀ b, (fiberMap f hf b).IsWeakHomotopyEquivalence := by
  have hcomm : q.comp f = (ContinuousMap.id B).comp p := by rw [hf, id_comp]
  refine Iff.trans ?_ (hq.isHomotopyCartesian_iff_forall_fiber hp hcomm (φ := fiberMap f hf)
    (coe_fiberMap f hf))
  rw [isHomotopyCartesian_iff_homotopy]
  exact (Homotopy.isHomotopyCartesian_iff_top_of_bot _ .id).symm

/-- For a weak homotopy equivalence `f` over `B` which restricts to weak homotopy equivalences on
fibres, the source is a quasifibration as soon as the target is. -/
theorem IsQuasifibration.of_fiberMap {q : C(E', B)} (hq : q.IsQuasifibration) {f : C(E, E')}
    (hf : q.comp f = p) (hfw : f.IsWeakHomotopyEquivalence)
    (hfib : ∀ b, (fiberMap f hf b).IsWeakHomotopyEquivalence) : p.IsQuasifibration := by
  have hcomm : q.comp f = (ContinuousMap.id B).comp p := by rw [hf, id_comp]
  refine (hq.isHomotopyCartesian_iff_isQuasifibration hcomm (φ := fiberMap f hf)
    (coe_fiberMap f hf) hfib).1 ?_
  rw [isHomotopyCartesian_iff_homotopy]
  exact (Homotopy.isHomotopyCartesian_iff_top_of_bot _ .id).2 hfw

/-! ### Pullbacks and restrictions -/

/-- **Pullbacks of a quasifibration.** Let `p : E → B` be a quasifibration and `h : B' → B` any
map. The strict pullback `E ×_B B' → B'` is a quasifibration if and only if its comparison with the
homotopy pullback of `p` and `h` is a weak homotopy equivalence. -/
theorem IsQuasifibration.isWeakHomotopyEquivalence_ofPullback_left_iff (hp : p.IsQuasifibration)
    (h : C(B', B)) :
    (HomotopyPullback.ofPullback p h).IsWeakHomotopyEquivalence ↔
      (pullbackSnd ⇑p ⇑h).IsQuasifibration := by
  have hcomm : p.comp (pullbackFst ⇑p ⇑h) = h.comp (pullbackSnd ⇑p ⇑h) :=
    ContinuousMap.ext fun x ↦ by
      simpa [Function.Pullback.fst, Function.Pullback.snd] using x.property
  -- The fibre of the pullback over `b'` is the fibre of `p` over `h b'`.
  let e (b' : B') : pullbackSnd ⇑p ⇑h ⁻¹' {b'} ≃ₜ p ⁻¹' {h b'} :=
    ((Homeomorph.pullbackComm ⇑p ⇑h).sets
      (by ext; simp [Function.Pullback.fst, Function.Pullback.snd])).trans
      (Function.Pullback.fstPreimageHomeomorph b')
  have hlift : HomotopyPullback.ofPullback p h = HomotopyPullback.liftStrict hcomm :=
    ContinuousMap.ext fun x ↦ Subtype.ext <| by
      simp [Function.Pullback.fst, Function.Pullback.snd]
  rw [hlift, ← isHomotopyCartesian_iff]
  exact hp.isHomotopyCartesian_iff_isQuasifibration hcomm (φ := fun b' ↦ (e b').toContinuousMap)
    (fun b' x ↦ by simp [e, Function.Pullback.fst, Function.Pullback.snd])
    fun b' ↦ (e b').isWeakHomotopyEquivalence

/-- **Pullbacks of a quasifibration**, on the other side: for a quasifibration `p : E → B` and any
map `h : B' → B`, the strict pullback `B' ×_B E → B'` is a quasifibration if and only if its
comparison with the homotopy pullback of `h` and `p` is a weak homotopy equivalence. -/
theorem IsQuasifibration.isWeakHomotopyEquivalence_ofPullback_right_iff (hp : p.IsQuasifibration)
    (h : C(B', B)) :
    (HomotopyPullback.ofPullback h p).IsWeakHomotopyEquivalence ↔
      (pullbackFst ⇑h ⇑p).IsQuasifibration := by
  have hcomm : p.comp (pullbackSnd ⇑h ⇑p) = h.comp (pullbackFst ⇑h ⇑p) :=
    ContinuousMap.ext fun x ↦ by
      simpa [Function.Pullback.fst, Function.Pullback.snd] using x.property.symm
  let e (b' : B') : pullbackFst ⇑h ⇑p ⁻¹' {b'} ≃ₜ p ⁻¹' {h b'} :=
    (Homeomorph.setCongr (by rw [coe_pullbackFst])).trans
      (Function.Pullback.fstPreimageHomeomorph b')
  have hlift : HomotopyPullback.ofPullback h p = HomotopyPullback.liftStrict hcomm.symm :=
    ContinuousMap.ext fun x ↦ Subtype.ext <| by
      simp [Function.Pullback.fst, Function.Pullback.snd]
  rw [hlift, ← isHomotopyCartesian_iff, isHomotopyCartesian_symm_iff]
  exact hp.isHomotopyCartesian_iff_isQuasifibration hcomm (φ := fun b' ↦ (e b').toContinuousMap)
    (fun b' x ↦ by simp [e]) fun b' ↦ (e b').isWeakHomotopyEquivalence

/-- The square comparing the restriction `p⁻¹(U) → U` of `p : E → B` with `p` commutes. -/
theorem comp_subtypeVal_restrictPreimage (p : C(E, B)) (U : Set B) :
    p.comp (subtypeVal (p ⁻¹' U)) = (subtypeVal U).comp (p.restrictPreimage U) :=
  rfl

/-- The restriction of `p` to the fibre over `b`, as a square over the inclusion of `b`, is
homotopy-cartesian if and only if the inclusion of the fibre into the homotopy fibre is a weak
homotopy equivalence. -/
theorem isHomotopyCartesian_restrictPreimage_singleton_iff (p : C(E, B)) (b : B) :
    IsHomotopyCartesian (comp_subtypeVal_restrictPreimage p {b}) ↔
      (MappingPathFiber.ofFiber p b).IsWeakHomotopyEquivalence :=
  isHomotopyCartesian_fiber_iff_ofFiber (h := subtypeVal {b}) rfl
    (comp_subtypeVal_restrictPreimage p {b})

/-- **Distinguished subspaces.** Let `p : E → B` be a quasifibration and `U ⊆ B`. The restriction
`p⁻¹(U) → U` is a quasifibration if and only if `p⁻¹(U)` is the homotopy pullback of `p` along the
inclusion of `U`. -/
theorem IsQuasifibration.isHomotopyCartesian_restrictPreimage_iff (hp : p.IsQuasifibration)
    (U : Set B) :
    IsHomotopyCartesian (comp_subtypeVal_restrictPreimage p U) ↔
      (p.restrictPreimage U).IsQuasifibration := by
  -- The fibre of the restriction over `b` is the fibre of `p` over `b`.
  let e (b : U) : p.restrictPreimage U ⁻¹' {b} ≃ₜ p ⁻¹' {subtypeVal U b} :=
    (Homeomorph.setCongr (t := Subtype.val ⁻¹' (p ⁻¹' {(b : B)}))
      (by ext; simp [Subtype.ext_iff])).trans
      (Homeomorph.Set.preimageVal (s := p ⁻¹' U) (t := p ⁻¹' {(b : B)})
        (Set.preimage_mono (Set.singleton_subset_iff.2 b.property)))
  exact hp.isHomotopyCartesian_iff_isQuasifibration _ (φ := fun b ↦ (e b).toContinuousMap)
    (fun _ _ ↦ congrArg Subtype.val (Homeomorph.Set.preimageVal_apply _ _))
    fun b ↦ (e b).isWeakHomotopyEquivalence

/-! ### Contractible bases -/

/-- **Quasifibrations over a contractible base.** A map to a contractible space is a quasifibration
if and only if the inclusion of each of its fibres into the total space is a weak homotopy
equivalence. -/
theorem isQuasifibration_iff_of_contractibleSpace [ContractibleSpace B] :
    p.IsQuasifibration ↔ ∀ b, (subtypeVal (p ⁻¹' {b})).IsWeakHomotopyEquivalence := by
  refine forall_congr' fun b ↦ ?_
  have hproj : (MappingPathFiber.proj p b).IsWeakHomotopyEquivalence :=
    MappingPathFiber.projHomotopyEquiv_toFun p b ▸
      (MappingPathFiber.projHomotopyEquiv p b).isWeakHomotopyEquivalence
  rw [← hproj.postcomp_iff, MappingPathFiber.proj_comp_ofFiber]
  rfl

end ContinuousMap

/-! ### Fibrations -/

/-- **Hurewicz fibrations are quasifibrations.** -/
theorem TauCeti.IsHurewiczFibration.isQuasifibration {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] {p : C(E, B)} (hp : IsHurewiczFibration.{u} p) : p.IsQuasifibration :=
  hp.isWeakHomotopyEquivalence_ofFiber

/-- **Serre fibrations are quasifibrations.** -/
theorem TauCeti.TopCat.isQuasifibration_of_mem_serreFibrations {E B : _root_.TopCat.{u}}
    {p : E ⟶ B} (hp : serreFibrations p) : p.hom.IsQuasifibration :=
  isWeakHomotopyEquivalence_ofFiber hp

namespace ContinuousMap

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- A homeomorphism, in particular the identity, is a quasifibration. -/
theorem _root_.Homeomorph.isQuasifibration (e : E ≃ₜ B) : e.toContinuousMap.IsQuasifibration :=
  IsHurewiczFibration.isQuasifibration (e.isHurewiczFibration : IsHurewiczFibration.{0} e)

/-- The identity of a space is a quasifibration. -/
theorem isQuasifibration_id : (ContinuousMap.id B).IsQuasifibration :=
  (Homeomorph.refl B).isQuasifibration

/-- The projection of a product to a factor is a quasifibration. -/
theorem isQuasifibration_fst (F : Type*) [TopologicalSpace F] :
    (ContinuousMap.fst : C(B × F, B)).IsQuasifibration :=
  IsHurewiczFibration.isQuasifibration (isHurewiczFibration_fst.{0} F)

end ContinuousMap
