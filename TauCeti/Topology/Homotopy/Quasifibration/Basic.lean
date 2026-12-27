/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
public import TauCeti.Topology.Homotopy.MappingPath.Lift

/-!
# Quasifibrations

A continuous map `p : E → B` is a **quasifibration** (`ContinuousMap.IsQuasifibration`) when, for
every point `b` of `B`, the inclusion `MappingPathFiber.ofFiber p b` of the fibre `p⁻¹(b)` into the
homotopy fibre of `p` over `b`, by constant paths, is a weak homotopy equivalence. Hurewicz and
Serre fibrations are quasifibrations. The converse fails: a quasifibration need not lift paths, and
its fibres are compared only up to weak homotopy equivalence. Under suitable hypotheses, such as the
criteria of Dold and Thom for gluing, and homotopy-cartesian face squares for realisations of
simplicial spaces, quasifibrations can be glued and realised where lifting properties are lost.
Gluing over open covers is in `TauCeti.Topology.Homotopy.Quasifibration.OpenCover`, and the
criterion for deformations is in `TauCeti.Topology.Homotopy.Quasifibration.Deformation`.

Unlike Dold and Thom, we do not require a quasifibration to be surjective. For example, `∅ → B` is a
quasifibration, since its fibres and homotopy fibres are all empty. Surjectivity is automatic when
`E` is nonempty and `B` is path-connected (`ContinuousMap.IsQuasifibration.surjective`).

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
* `ContinuousMap.isQuasifibration_of_subsingleton`: every map to a point is a quasifibration.
* `ContinuousMap.IsQuasifibration.isHomotopyCartesian_iff_forall_fiber`: a commutative square of
  quasifibrations is homotopy-cartesian exactly when it induces weak homotopy equivalences of
  fibres.
* `ContinuousMap.IsQuasifibration.isHomotopyCartesian_iff_forall_ofFiber`: a commutative square from
  a quasifibration `p'` to `p` which induces weak homotopy equivalences of fibres is
  homotopy-cartesian exactly when, for every `b'`, the inclusion of the fibre of `p` over `h b'` in
  its homotopy fibre is a weak homotopy equivalence.
* `ContinuousMap.IsQuasifibration.isWeakHomotopyEquivalence_iff_forall_fiberMap`: a map between
  quasifibrations over the same base is a weak homotopy equivalence exactly when it is one on each
  fibre.
* `ContinuousMap.IsQuasifibration.isWeakHomotopyEquivalence_iff_forall_fiber`: more generally, this
  holds for squares of quasifibrations with a weak homotopy equivalence of bases.
* `ContinuousMap.IsQuasifibration.of_square`: a map equivalent to a quasifibration, with equivalent
  fibres, is a quasifibration.
* `ContinuousMap.isQuasifibration_iff_of_fiberMap`,
  `ContinuousMap.isQuasifibration_comp_homeomorph_iff`: invariance under weak homotopy equivalences
  over the base which restrict to weak homotopy equivalences of fibres, and under homeomorphisms.
* `ContinuousMap.IsQuasifibration.surjective`: a quasifibration with nonempty total space over a
  path-connected base is surjective.
* `ContinuousMap.IsQuasifibration.isWeakHomotopyEquivalence_ofPullback_left_iff`,
  `ContinuousMap.IsQuasifibration.isHomotopyCartesian_restrictPreimage_iff`: pullbacks and
  restrictions of a quasifibration.
* `ContinuousMap.IsQuasifibration.isHomotopyCartesian_restrictPreimage_comp_inclusion_iff`: when
  `p⁻¹(A)` is the homotopy pullback of `p⁻¹(A')`, for a distinguished subspace `A ⊆ A'`.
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
equivalence. Surjectivity of `p` is not required. -/
def IsQuasifibration (p : C(E, B)) : Prop :=
  ∀ b : B, (MappingPathFiber.ofFiber p b).IsWeakHomotopyEquivalence

theorem isQuasifibration_iff :
    p.IsQuasifibration ↔ ∀ b : B, (MappingPathFiber.ofFiber p b).IsWeakHomotopyEquivalence :=
  Iff.rfl

/-- For a quasifibration, the inclusion of the fibre over `b` in the homotopy fibre by constant
paths is a weak homotopy equivalence. -/
theorem IsQuasifibration.isWeakHomotopyEquivalence_ofFiber (hp : p.IsQuasifibration) (b : B) :
    (MappingPathFiber.ofFiber p b).IsWeakHomotopyEquivalence :=
  hp b

/-- For a quasifibration `p`, a point of `E` whose image is joined to `b` is joined to a point of
`p⁻¹(b)`. -/
theorem IsQuasifibration.exists_joined_fiber (hp : p.IsQuasifibration) {b : B} {e : E}
    (he : Joined b (p e)) : ∃ e' ∈ p ⁻¹' {b}, Joined e' e := by
  obtain ⟨γ⟩ := he.symm
  obtain ⟨e', h⟩ := (hp b).exists_joined ⟨(e, γ.toContinuousMap), γ.source, γ.target⟩
  exact ⟨e', e'.property, by simpa using h.map (MappingPathFiber.proj p b).continuous⟩

/-- A quasifibration over a path-connected space, with nonempty total space, is surjective. -/
theorem IsQuasifibration.surjective [PathConnectedSpace B] [Nonempty E] (hp : p.IsQuasifibration) :
    Function.Surjective p := fun b ↦
  have ⟨e, he, _⟩ := hp.exists_joined_fiber
    (PathConnectedSpace.joined b (p (Classical.arbitrary E)))
  ⟨e, he⟩

/-! ### Squares, and maps over a common base -/

section Square

variable {α : C(E', E)} {p' : C(E', B')} {h : C(B', B)}

/-- **Fibre criterion for homotopy-cartesian squares of quasifibrations.** A commutative square
between quasifibrations is homotopy-cartesian if and only if it induces a weak homotopy equivalence
`φ b' : p'⁻¹(b') → p⁻¹(h b')` of fibres for every `b'`. -/
theorem IsQuasifibration.isHomotopyCartesian_iff_forall_fiber (hp : p.IsQuasifibration)
    (hp' : p'.IsQuasifibration) (hcomm : p.comp α = h.comp p')
    {φ : ∀ b', C(p' ⁻¹' {b'}, p ⁻¹' {h b'})} (hφ : ∀ b' x, (φ b' x : E) = α x) :
    IsHomotopyCartesian hcomm ↔ ∀ b', (φ b').IsWeakHomotopyEquivalence :=
  TauCeti.isHomotopyCartesian_iff_forall_fiber hcomm (fun b' ↦ hp (h b')) hp' hφ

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

/-- **When a square with equivalent fibres is homotopy-cartesian**, for a quasifibration `p'`. Let
a commutative square from a quasifibration `p'` to `p` induce weak homotopy equivalences
`φ b' : p'⁻¹(b') → p⁻¹(h b')` of fibres. It is homotopy-cartesian if and only if, for every `b'`,
the inclusion of the fibre of `p` over `h b'` in its homotopy fibre, by constant paths, is a weak
homotopy equivalence. -/
theorem IsQuasifibration.isHomotopyCartesian_iff_forall_ofFiber (hp' : p'.IsQuasifibration)
    (hcomm : p.comp α = h.comp p') {φ : ∀ b', C(p' ⁻¹' {b'}, p ⁻¹' {h b'})}
    (hφ : ∀ b' x, (φ b' x : E) = α x) (hφw : ∀ b', (φ b').IsWeakHomotopyEquivalence) :
    IsHomotopyCartesian hcomm ↔
      ∀ b', (MappingPathFiber.ofFiber p (h b')).IsWeakHomotopyEquivalence := by
  rw [isHomotopyCartesian_iff_forall_mappingPathFiber]
  refine forall_congr' fun b' ↦ ?_
  rw [← (hp' b').precomp_iff, MappingPathFiber.map_comp_ofFiber _ _ _ _ (hφ b'),
    (hφw b').precomp_iff]

/-- **Fibre criterion for weak homotopy equivalences.** Let a commutative square from a
quasifibration `p'` to a quasifibration `p` have a weak homotopy equivalence `h` of bases. The map
`α` of total spaces is a weak homotopy equivalence if and only if the map of fibres
`φ b' : p'⁻¹(b') → p⁻¹(h b')` is one for every `b'`. -/
theorem IsQuasifibration.isWeakHomotopyEquivalence_iff_forall_fiber (hp : p.IsQuasifibration)
    (hp' : p'.IsQuasifibration) (hcomm : p.comp α = h.comp p') (hh : h.IsWeakHomotopyEquivalence)
    {φ : ∀ b', C(p' ⁻¹' {b'}, p ⁻¹' {h b'})} (hφ : ∀ b' x, (φ b' x : E) = α x) :
    α.IsWeakHomotopyEquivalence ↔ ∀ b', (φ b').IsWeakHomotopyEquivalence :=
  (isHomotopyCartesian_iff_top_of_bot hcomm hh).symm.trans
    (hp.isHomotopyCartesian_iff_forall_fiber hp' hcomm hφ)

/-- **Fibres and homotopy fibres in an equivalence of maps.** In a commutative square from `p'` to
`p` with weak homotopy equivalences `α` and `h` as horizontal maps, suppose that the map
`φ : p'⁻¹(b') → p⁻¹(h b')` of fibres over one point is a weak homotopy equivalence. Then the
inclusion of the fibre of `p'` over `b'` in its homotopy fibre, by constant paths, is a weak
homotopy equivalence if and only if that of the fibre of `p` over `h b'` is. -/
theorem isWeakHomotopyEquivalence_ofFiber_iff_of_square (hcomm : p.comp α = h.comp p')
    (hα : α.IsWeakHomotopyEquivalence) (hh : h.IsWeakHomotopyEquivalence) {b' : B'}
    {φ : C(p' ⁻¹' {b'}, p ⁻¹' {h b'})} (hφ : ∀ x, (φ x : E) = α x)
    (hφw : φ.IsWeakHomotopyEquivalence) :
    (MappingPathFiber.ofFiber p' b').IsWeakHomotopyEquivalence ↔
      (MappingPathFiber.ofFiber p (h b')).IsWeakHomotopyEquivalence := by
  rw [← (MappingPathFiber.isWeakHomotopyEquivalence_map hα hh hcomm.symm rfl).postcomp_iff,
    MappingPathFiber.map_comp_ofFiber _ _ _ _ hφ, hφw.precomp_iff]

/-- **Quasifibrations and equivalences of maps.** Let a commutative square from `p'` to a
quasifibration `p` have weak homotopy equivalences as horizontal maps and induce weak homotopy
equivalences `φ b' : p'⁻¹(b') → p⁻¹(h b')` of fibres. Then `p'` is a quasifibration. -/
theorem IsQuasifibration.of_square (hp : p.IsQuasifibration) (hcomm : p.comp α = h.comp p')
    (hα : α.IsWeakHomotopyEquivalence) (hh : h.IsWeakHomotopyEquivalence)
    {φ : ∀ b', C(p' ⁻¹' {b'}, p ⁻¹' {h b'})} (hφ : ∀ b' x, (φ b' x : E) = α x)
    (hφw : ∀ b', (φ b').IsWeakHomotopyEquivalence) : p'.IsQuasifibration := fun b' ↦
  (isWeakHomotopyEquivalence_ofFiber_iff_of_square hcomm hα hh (hφ b') (hφw b')).2 (hp (h b'))

end Square

/-- **Fibre criterion over a common base.** A map `f` between quasifibrations over `B` is a weak
homotopy equivalence if and only if it restricts to one on the fibres over every point. -/
theorem IsQuasifibration.isWeakHomotopyEquivalence_iff_forall_fiberMap {q : C(E', B)}
    (hp : p.IsQuasifibration) (hq : q.IsQuasifibration) {f : C(E, E')} (hf : q.comp f = p) :
    f.IsWeakHomotopyEquivalence ↔ ∀ b, (fiberMap f hf b).IsWeakHomotopyEquivalence := by
  exact hq.isWeakHomotopyEquivalence_iff_forall_fiber hp (h := .id B) (by rw [hf, id_comp]) .id
    (φ := fiberMap f hf) (coe_fiberMap f hf)

/-- **Equivalent maps over a common base.** Let `f` be a weak homotopy equivalence from `p` to `q`
over `B` which restricts to weak homotopy equivalences on fibres. Then `p` is a quasifibration if
and only if `q` is. -/
theorem isQuasifibration_iff_of_fiberMap {q : C(E', B)} {f : C(E, E')} (hf : q.comp f = p)
    (hfw : f.IsWeakHomotopyEquivalence)
    (hfib : ∀ b, (fiberMap f hf b).IsWeakHomotopyEquivalence) :
    p.IsQuasifibration ↔ q.IsQuasifibration :=
  forall_congr' fun b ↦ isWeakHomotopyEquivalence_ofFiber_iff_of_square (h := .id B)
    (by rw [hf, id_comp]) hfw .id (φ := fiberMap f hf b) (coe_fiberMap f hf b) (hfib b)

/-- Precomposition with a homeomorphism of the total space preserves and reflects
quasifibrations. -/
theorem isQuasifibration_comp_homeomorph_iff (e : E' ≃ₜ E) :
    (p.comp e.toContinuousMap).IsQuasifibration ↔ p.IsQuasifibration := by
  refine isQuasifibration_iff_of_fiberMap rfl e.isWeakHomotopyEquivalence fun b ↦ ?_
  convert (e.subtype (p := fun x ↦ p.comp e.toContinuousMap x = b) (q := fun x ↦ p x = b)
    fun _ ↦ .rfl).isWeakHomotopyEquivalence
  exact ContinuousMap.ext fun x ↦ Subtype.ext (coe_fiberMap _ _ _ x)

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
  rw [HomotopyPullback.isWeakHomotopyEquivalence_ofPullback_comm_iff p h,
    hp.isWeakHomotopyEquivalence_ofPullback_left_iff h, ← pullbackSnd_comp_pullbackComm,
    isQuasifibration_comp_homeomorph_iff]

/-- **Distinguished subspaces.** Let `p : E → B` be a quasifibration and `U ⊆ B`. The restriction
`p⁻¹(U) → U` is a quasifibration if and only if `p⁻¹(U)` is the homotopy pullback of `p` along the
inclusion of `U`. -/
theorem IsQuasifibration.isHomotopyCartesian_restrictPreimage_iff (hp : p.IsQuasifibration)
    (U : Set B) :
    IsHomotopyCartesian (comp_subtypeVal_eq_subtypeVal_comp_restrictPreimage p U) ↔
      (p.restrictPreimage U).IsQuasifibration := by
  -- The fibre of the restriction over `b` is the fibre of `p` over `b`.
  let e (b : U) : p.restrictPreimage U ⁻¹' {b} ≃ₜ p ⁻¹' {(b : B)} :=
    (p.preimageSingletonHomeomorphFiber b.property).symm
  exact hp.isHomotopyCartesian_iff_isQuasifibration _ (φ := fun b ↦ (e b).toContinuousMap)
    (fun b x ↦ p.coe_preimageSingletonHomeomorphFiber_symm_apply b.property x)
    fun b ↦ (e b).isWeakHomotopyEquivalence

/-- **Distinguished subspaces of a subspace.** Let `A ⊆ A'` be subspaces of `B` such that `p`
restricts to a quasifibration over `A`. Then `p⁻¹(A)` is the homotopy pullback of `p⁻¹(A')` along
the inclusion of `A` if and only if, for every point `b` of `A`, the inclusion of the
fibre over `b` of the restriction `p⁻¹(A') → A'` in its homotopy fibre, by constant paths, is a weak
homotopy equivalence. -/
theorem IsQuasifibration.isHomotopyCartesian_restrictPreimage_comp_inclusion_iff
    {A A' : Set B} (h : A ⊆ A') (hA : (p.restrictPreimage A).IsQuasifibration) :
    IsHomotopyCartesian (p.restrictPreimage_comp_inclusion h) ↔
      ∀ b : A, (MappingPathFiber.ofFiber (p.restrictPreimage A')
        (inclusion h b)).IsWeakHomotopyEquivalence := by
  let e (b : A) : p.restrictPreimage A ⁻¹' {b} ≃ₜ p.restrictPreimage A' ⁻¹' {inclusion h b} :=
    (p.preimageSingletonHomeomorphFiber b.property).symm.trans
      (p.preimageSingletonHomeomorphFiber (h b.property))
  exact hA.isHomotopyCartesian_iff_forall_ofFiber _ (φ := fun b ↦ (e b).toContinuousMap)
    (fun b x ↦ Subtype.ext <|
      (p.coe_coe_preimageSingletonHomeomorphFiber_apply (h b.property) _).trans
        (p.coe_preimageSingletonHomeomorphFiber_symm_apply b.property x))
    fun b ↦ (e b).isWeakHomotopyEquivalence

/-- Restricting to the whole base does not change whether a map is a quasifibration. As a simp
lemma it is tried before the subterms are simplified, since `simp` would otherwise first rewrite
`p ⁻¹' univ` in the type of the restriction. -/
@[simp↓]
theorem isQuasifibration_restrictPreimage_univ_iff :
    (p.restrictPreimage Set.univ).IsQuasifibration ↔ p.IsQuasifibration := by
  rw [isQuasifibration_iff, isQuasifibration_iff, (Homeomorph.Set.univ B).symm.forall_congr_left]
  refine forall_congr' fun b ↦ ?_
  exact isWeakHomotopyEquivalence_ofFiber_iff_of_square
    (comp_subtypeVal_eq_subtypeVal_comp_restrictPreimage p Set.univ)
    (Homeomorph.Set.univ E).isWeakHomotopyEquivalence
    (Homeomorph.Set.univ B).isWeakHomotopyEquivalence
    (φ := (p.preimageSingletonHomeomorphFiber b.property).symm.toContinuousMap)
    (p.coe_preimageSingletonHomeomorphFiber_symm_apply b.property)
    (Homeomorph.isWeakHomotopyEquivalence _)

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
  have hcomp : (MappingPathFiber.proj p b).comp (MappingPathFiber.ofFiber p b) =
      subtypeVal (p ⁻¹' {b}) := MappingPathFiber.proj_comp_ofFiber p b
  rw [← hproj.postcomp_iff, hcomp]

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

/-- Every map to a space with at most one point is a quasifibration. -/
theorem isQuasifibration_of_subsingleton [Subsingleton B] (p : C(E, B)) : p.IsQuasifibration :=
  IsHurewiczFibration.isQuasifibration
    (isHurewiczFibration_of_subsingleton : IsHurewiczFibration.{0} p)

end ContinuousMap
