/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Quasifibration.Basic

/-!
# Quasifibrations and deformations

Let `p : E → B` be a continuous map, and let `E' ⊆ E` and `B' ⊆ B` be subspaces such that `p`
restricts to a quasifibration `E' → B'`. The criterion of Dold and Thom for deformations says that
`p` is a quasifibration if `E` and `B` can be deformed into `E'` and `B'`, compatibly with `p`, in
such a way that the end map `p⁻¹(b) → p⁻¹(r b) ∩ E'` of the deformation on each fibre is a weak
homotopy equivalence (`ContinuousMap.IsQuasifibration.of_deformation`). It extends a quasifibration
from a subspace of the base, such as a stage of a filtration, to a neighbourhood which deforms into
it. The case `E' = p⁻¹(B')` is `ContinuousMap.IsQuasifibration.of_restrictPreimage_of_deformation`.

Only the end maps `f : E → E` and `r : B → B` of the two deformations matter: they have to be
homotopic to the identity, to take their values in `E'` and `B'`, and to satisfy `p ∘ f = r ∘ p`,
which is part of the statement that `f` maps `p⁻¹(b)` to `p⁻¹(r b)`. The deformations need not be
compatible with `p` at intermediate times. They also need not preserve `E'` and `B'`, as is usually
required. The reason is the following. The maps of homotopy fibres

```
hofib(p, b) → hofib(p|E', r b) → hofib(p, r b)
```

induced by `f` and `r` and by the inclusions compose to a weak homotopy equivalence, as `f` and `r`
are weak homotopy equivalences. The inclusion of `p⁻¹(b)` in the first homotopy fibre, followed by
the first map, is a weak homotopy equivalence too: up to the weak homotopy equivalence
`p⁻¹(b) → p⁻¹(r b) ∩ E'` it is the inclusion of a fibre of the quasifibration `p|E'` in its homotopy
fibre. By the two-out-of-six property the inclusion of `p⁻¹(b)` in the homotopy fibre is a weak
homotopy equivalence. The argument applies to any map `p` which is dominated by a quasifibration in
this sense (`ContinuousMap.IsQuasifibration.of_square_of_square`).

The condition on fibres is also necessary: a map of a quasifibration to itself whose components are
homotopic to the identity is a weak homotopy equivalence on fibres
(`ContinuousMap.IsQuasifibration.isWeakHomotopyEquivalence_fiber_of_homotopic_id`).

## Main declarations

* `ContinuousMap.isWeakHomotopyEquivalence_ofFiber_of_square_of_square`,
  `ContinuousMap.IsQuasifibration.of_square_of_square`: a map dominated by a quasifibration, with
  equivalent fibres, is a quasifibration.
* `ContinuousMap.IsQuasifibration.of_deformation`: the criterion for deformations into subspaces
  `E'` of `E` and `B'` of `B`.
* `ContinuousMap.IsQuasifibration.of_restrictPreimage_of_deformation`: the criterion for a
  deformation into a distinguished subspace `B'` of `B`, with `E' = p⁻¹(B')`.
* `ContinuousMap.IsQuasifibration.isWeakHomotopyEquivalence_fiber_of_homotopic_id`: the condition on
  fibres in these criteria is necessary.
* `ContinuousMap.isQuasifibration_iff_of_deformation`: when the inclusions of `B'` and `p⁻¹(B')` are
  weak homotopy equivalences, the conditions of the criterion are necessary and sufficient.

## References

* A. Dold and R. Thom, *Quasifaserungen und unendliche symmetrische Produkte*, Annals of
  Mathematics **67** (1958), 239–281.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.K, Lemma 4K.3(c).
* J. P. May, *Weak equivalences and quasifibrations*, in *Groups of self-equivalences and related
  topics*, Lecture Notes in Mathematics 1425, Springer, 1990, 91–101, Lemma 2.5.
-/

public section

open Set TauCeti

namespace ContinuousMap

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-! ### Maps dominated by a quasifibration -/

section Square

variable {E₁ B₁ : Type*} [TopologicalSpace E₁] [TopologicalSpace B₁] {p₁ : C(E₁, B₁)}
  {f : C(E, E₁)} {r : C(B, B₁)} {i : C(E₁, E)} {j : C(B₁, B)}

/-- If `f` restricts to maps `p⁻¹(b) → p₁⁻¹(r b)` of fibres, then `(f, r)` is a commutative square
from `p` to `p₁`. -/
private theorem comp_eq_comp_of_fiber {φ : ∀ b, C(p ⁻¹' {b}, p₁ ⁻¹' {r b})}
    (hφ : ∀ b x, (φ b x : E₁) = f x) : p₁.comp f = r.comp p := by
  ext e
  have h : p₁ (φ (p e) ⟨e, rfl⟩) = r (p e) := (φ (p e) ⟨e, rfl⟩).property
  rwa [hφ] at h

/-- **Fibres and homotopy fibres of a dominated map.** Let `(f, r)` be a commutative square from `p`
to `p₁`, and `(i, j)` one from `p₁` to `p`, such that `i ∘ f` and `j ∘ r` are weak homotopy
equivalences. If the fibre of `p₁` over `r b` is its homotopy fibre, up to weak homotopy
equivalence, and `f` restricts to a weak homotopy equivalence `φ : p⁻¹(b) → p₁⁻¹(r b)`, then the
fibre of `p` over `b` is its homotopy fibre, up to weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_ofFiber_of_square_of_square (hfr : p₁.comp f = r.comp p)
    (hij : p.comp i = j.comp p₁) (hif : (i.comp f).IsWeakHomotopyEquivalence)
    (hjr : (j.comp r).IsWeakHomotopyEquivalence) {b : B}
    (hp₁ : (MappingPathFiber.ofFiber p₁ (r b)).IsWeakHomotopyEquivalence)
    {φ : C(p ⁻¹' {b}, p₁ ⁻¹' {r b})} (hφ : ∀ x, (φ x : E₁) = f x)
    (hφw : φ.IsWeakHomotopyEquivalence) :
    (MappingPathFiber.ofFiber p b).IsWeakHomotopyEquivalence := by
  have h₁ : ((MappingPathFiber.map f r hfr.symm rfl).comp
      (MappingPathFiber.ofFiber p b)).IsWeakHomotopyEquivalence :=
    (isWeakHomotopyEquivalence_map_comp_ofFiber_iff hfr hp₁ hφ).2 hφw
  have h₂ : ((MappingPathFiber.map i j hij.symm rfl).comp
      (MappingPathFiber.map (k := b) f r hfr.symm rfl)).IsWeakHomotopyEquivalence := by
    rw [MappingPathFiber.map_comp]
    exact MappingPathFiber.isWeakHomotopyEquivalence_map hif hjr _ _
  exact (h₁.of_comp_of_comp h₂).of_postcomp h₁

/-- **Maps dominated by a quasifibration.** Let `p₁` be a quasifibration, let `f : E → E₁` and
`r : B → B₁` restrict to weak homotopy equivalences `φ b : p⁻¹(b) → p₁⁻¹(r b)` of fibres, so that
`p₁ ∘ f = r ∘ p`, and let `(i, j)` be a commutative square from `p₁` to `p` such that `i ∘ f` and
`j ∘ r` are weak homotopy equivalences. Then `p` is a quasifibration. -/
theorem IsQuasifibration.of_square_of_square (hp₁ : p₁.IsQuasifibration)
    (hij : p.comp i = j.comp p₁) (hif : (i.comp f).IsWeakHomotopyEquivalence)
    (hjr : (j.comp r).IsWeakHomotopyEquivalence)
    {φ : ∀ b, C(p ⁻¹' {b}, p₁ ⁻¹' {r b})} (hφ : ∀ b x, (φ b x : E₁) = f x)
    (hφw : ∀ b, (φ b).IsWeakHomotopyEquivalence) : p.IsQuasifibration :=
  have hfr : p₁.comp f = r.comp p := comp_eq_comp_of_fiber hφ
  isQuasifibration_iff.2 fun b ↦ isWeakHomotopyEquivalence_ofFiber_of_square_of_square hfr hij hif
    hjr (hp₁.isWeakHomotopyEquivalence_ofFiber (r b)) (hφ b) (hφw b)

end Square

/-! ### Deformations into subspaces -/

section Deformation

variable {f : C(E, E)} {r : C(B, B)} {E' : Set E} {B' : Set B}

/-- **The criterion of Dold and Thom for deformations.** Let `p : E → B` restrict to a
quasifibration `p' : E' → B'` of subspaces. Let `f : E → E` and `r : B → B` be homotopic to the
identity, for instance the end maps of deformations of `E` and `B`, and suppose that `r` takes its
values in `B'` and that `f` restricts to a weak homotopy equivalence `φ b` from the fibre of `p`
over `b` to the fibre of `p'` over `r b`, for every `b`. In particular `f` takes its values in `E'`,
and `p ∘ f = r ∘ p`. Then `p` is a quasifibration. -/
theorem IsQuasifibration.of_deformation {p' : C(E', B')} (hp' : p'.IsQuasifibration)
    (hpp' : ∀ e, (p' e : B) = p e) (hf : f.Homotopic (.id E)) (hr : r.Homotopic (.id B))
    (hrB : ∀ b, r b ∈ B') {φ : ∀ b, C(p ⁻¹' {b}, p' ⁻¹' {⟨r b, hrB b⟩})}
    (hφ : ∀ b x, ((φ b x : E') : E) = f x) (hφw : ∀ b, (φ b).IsWeakHomotopyEquivalence) :
    p.IsQuasifibration :=
  have hfE (e : E) : f e ∈ E' := hφ (p e) ⟨e, rfl⟩ ▸ (φ (p e) ⟨e, rfl⟩).val.property
  let f' : C(E, E') := ⟨fun e ↦ ⟨f e, hfE e⟩, by fun_prop⟩
  let r' : C(B, B') := ⟨fun b ↦ ⟨r b, hrB b⟩, by fun_prop⟩
  have hf' : ((subtypeVal E').comp f').IsWeakHomotopyEquivalence := .of_homotopic .id hf.symm
  have hr' : ((subtypeVal B').comp r').IsWeakHomotopyEquivalence := .of_homotopic .id hr.symm
  have hij : p.comp (subtypeVal E') = (subtypeVal B').comp p' :=
    ContinuousMap.ext fun e ↦ (hpp' e).symm
  hp'.of_square_of_square hij hf' hr' (φ := φ) (fun b x ↦ Subtype.ext (hφ b x)) hφw

/-- **The criterion of Dold and Thom for deformations into a distinguished subspace.** Let `B'` be a
subspace of `B` such that the restriction `p⁻¹(B') → B'` of `p : E → B` is a quasifibration. Let
`f : E → E` and `r : B → B` be homotopic to the identity, and suppose that `r` takes its values in
`B'` and that `f` restricts to weak homotopy equivalences `φ b : p⁻¹(b) → p⁻¹(r b)` of fibres. Then
`p` is a quasifibration. -/
theorem IsQuasifibration.of_restrictPreimage_of_deformation
    (hp : (p.restrictPreimage B').IsQuasifibration) (hf : f.Homotopic (.id E))
    (hr : r.Homotopic (.id B)) (hrB : ∀ b, r b ∈ B') {φ : ∀ b, C(p ⁻¹' {b}, p ⁻¹' {r b})}
    (hφ : ∀ b x, (φ b x : E) = f x) (hφw : ∀ b, (φ b).IsWeakHomotopyEquivalence) :
    p.IsQuasifibration :=
  let e (b : B) := p.preimageSingletonHomeomorphFiber (hrB b)
  hp.of_deformation (fun _ ↦ rfl) hf hr hrB
    (φ := fun b ↦ (e b).toContinuousMap.comp (φ b)) (fun b x ↦
      (p.coe_coe_preimageSingletonHomeomorphFiber_apply (hrB b) (φ b x)).trans (hφ b x))
    fun b ↦ (e b).isWeakHomotopyEquivalence.comp (hφw b)

/-- **The condition on fibres is necessary.** Let `p : E → B` be a quasifibration, and let
`f : E → E` and `r : B → B` be homotopic to the identity. If `f` restricts to maps
`φ b : p⁻¹(b) → p⁻¹(r b)` of fibres, then these are weak homotopy equivalences. -/
theorem IsQuasifibration.isWeakHomotopyEquivalence_fiber_of_homotopic_id (hp : p.IsQuasifibration)
    (hf : f.Homotopic (.id E)) (hr : r.Homotopic (.id B)) {φ : ∀ b, C(p ⁻¹' {b}, p ⁻¹' {r b})}
    (hφ : ∀ b x, (φ b x : E) = f x) (b : B) : (φ b).IsWeakHomotopyEquivalence :=
  (isWeakHomotopyEquivalence_map_comp_ofFiber_iff (comp_eq_comp_of_fiber hφ)
    (hp.isWeakHomotopyEquivalence_ofFiber (r b)) (hφ b)).1
    ((MappingPathFiber.isWeakHomotopyEquivalence_map (.of_homotopic .id hf.symm)
      (.of_homotopic .id hr.symm) _ _).comp (hp.isWeakHomotopyEquivalence_ofFiber b))

/-- **Deformations into a weakly equivalent subspace.** Let `B'` be a subspace of `B` such that the
inclusions of `B'` in `B` and of `p⁻¹(B')` in `E` are weak homotopy equivalences, for instance
because deformations of `B` into `B'` and of `E` into `p⁻¹(B')` preserve these subspaces. Let
`f : E → E` and `r : B → B` be homotopic to the identity, and suppose that `r` takes its values in
`B'` and that `f` restricts to maps `φ b : p⁻¹(b) → p⁻¹(r b)` of fibres. Then `p : E → B` is a
quasifibration if and only if its restriction `p⁻¹(B') → B'` is one and every `φ b` is a weak
homotopy equivalence. -/
theorem isQuasifibration_iff_of_deformation
    (hE' : (subtypeVal (p ⁻¹' B')).IsWeakHomotopyEquivalence)
    (hB' : (subtypeVal B').IsWeakHomotopyEquivalence) (hf : f.Homotopic (.id E))
    (hr : r.Homotopic (.id B)) (hrB : ∀ b, r b ∈ B') {φ : ∀ b, C(p ⁻¹' {b}, p ⁻¹' {r b})}
    (hφ : ∀ b x, (φ b x : E) = f x) :
    p.IsQuasifibration ↔
      (p.restrictPreimage B').IsQuasifibration ∧ ∀ b, (φ b).IsWeakHomotopyEquivalence :=
  ⟨fun hp ↦ ⟨(hp.isHomotopyCartesian_restrictPreimage_iff B').1
      ((isHomotopyCartesian_iff_top_of_bot _ hB').2 hE'),
    hp.isWeakHomotopyEquivalence_fiber_of_homotopic_id hf hr hφ⟩,
    fun h ↦ h.1.of_restrictPreimage_of_deformation hf hr hrB hφ h.2⟩

end Deformation

end ContinuousMap
