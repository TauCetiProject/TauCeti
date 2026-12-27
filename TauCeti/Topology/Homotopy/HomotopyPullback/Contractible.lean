/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
import TauCeti.Topology.Homotopy.Contractible

/-!
# Homotopy-cartesian squares over contractible spaces

Over a contractible space `B` there is, up to homotopy, only one path between any two points, and
this path can be chosen continuously in its ends. Consequently the homotopy pullback of
`A --f--> B <--g-- C` is homotopy equivalent to the product `A × C`, by the two projections
(`TauCeti.HomotopyPullback.prodHomotopyEquiv`); the homotopy inverse is determined by a chosen
homotopy from `f ∘ fst` to `g ∘ snd` on `A × C`, which exists because `B` is contractible. Hence a
homotopy-commutative square

```
E' --α--> E
|         |
p'        p
v         v
B' --h--> B
```

with `B` contractible is homotopy-cartesian exactly when `(α, p') : E' → E × B'` is a weak homotopy
equivalence (`ContinuousMap.Homotopy.isHomotopyCartesian_iff_prodMk`).

If instead the corner `B'` is contractible, a nullhomotopy `K` of `p'` to a point `b'` turns the
filling homotopy `H` of the square into a map `H.toMappingPathFiber K : E' → hofib(p, h b')`,
`e' ↦ (α e', (H at e') followed by (h ∘ K at e'))`. The square is homotopy-cartesian exactly when
this map is a weak homotopy equivalence
(`ContinuousMap.Homotopy.isHomotopyCartesian_iff_toMappingPathFiber`). This criterion needs no
hypothesis on `B`. It is the form in which Quillen recognises homotopy fibres: a square over a
contractible `B'` is homotopy-cartesian exactly when `E'` is a homotopy fibre of `p`.

## Main declarations

* `TauCeti.HomotopyPullback.prodHomotopyEquiv`: over a contractible base, the homotopy pullback is
  homotopy equivalent to the product, by `(fst, snd)`.
* `TauCeti.HomotopyPullback.isWeakHomotopyEquivalence_prodMk_fst_snd`: hence `(fst, snd)` is a
  weak homotopy equivalence.
* `ContinuousMap.Homotopy.isHomotopyCartesian_iff_prodMk`, `TauCeti.isHomotopyCartesian_iff_prodMk`,
  `CategoryTheory.CommSq.isHomotopyCartesian_iff_prodMk`: the product criterion over a contractible
  base.
* `ContinuousMap.Homotopy.toMappingPathFiber`: the map from the source corner to the homotopy fibre
  induced by a nullhomotopy of `p'`.
* `TauCeti.isHomotopyCartesian_iff_map_comp_of_section`,
  `TauCeti.isHomotopyCartesian_iff_of_subsingleton`: the criterion for a given contraction of `p'`,
  and over a one-point corner.
* `ContinuousMap.isWeakHomotopyEquivalence_const_prodMk_id`: a slice of a product with a
  contractible space is a weak homotopy equivalence.
* `ContinuousMap.Homotopy.isHomotopyCartesian_iff_toMappingPathFiber`,
  `TauCeti.isHomotopyCartesian_iff_toMappingPathFiber`,
  `CategoryTheory.CommSq.isHomotopyCartesian_iff_toMappingPathFiber`: the criterion over a
  contractible corner.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Mathematics 341, Springer, 1973, §1,
  *The exact homotopy sequence*, pp. 96–97.
* M. Mather, *Pull-backs in homotopy theory*, Canad. J. Math. **28** (1976), 225–263.
-/

public section

open ContinuousMap unitInterval

universe u

/-! ### Slices and sections over contractible spaces -/

/-- If `X` is contractible, the slice `y ↦ (x, y) : Y → X × Y` is a weak homotopy equivalence. -/
theorem ContinuousMap.isWeakHomotopyEquivalence_const_prodMk_id {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace X] (x : X) :
    ((ContinuousMap.const Y x).prodMk (.id Y)).IsWeakHomotopyEquivalence := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact ((e.prodCongr (.refl Y)).trans
    (Homeomorph.punitProd Y).toHomotopyEquiv).isWeakHomotopyEquivalence.of_postcomp .id

/-- If `K` is contractible, every section of the projection from the homotopy fibre of `f : B → K`
to `B` is a weak homotopy equivalence. -/
theorem TauCeti.MappingPathFiber.isWeakHomotopyEquivalence_of_proj_comp_eq_id {B K : Type*}
    [TopologicalSpace B] [TopologicalSpace K] [ContractibleSpace K] {f : C(B, K)} {k : K}
    {s : C(B, MappingPathFiber f k)} (hs : (proj f k).comp s = .id B) :
    s.IsWeakHomotopyEquivalence :=
  (projHomotopyEquiv f k).isWeakHomotopyEquivalence.of_postcomp
    (by rw [projHomotopyEquiv_toFun, hs]; exact .id)

/-! ### The homotopy pullback over a contractible base -/

namespace TauCeti.HomotopyPullback

variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  {f : C(A, B)} {g : C(C, B)}

/-- **The homotopy pullback over a contractible base is the product.** If `B` is contractible,
the two projections `HomotopyPullback f g → A × C` form a homotopy equivalence. Its homotopy
inverse is the lift of the two projections of `A × C` along the given homotopy
`H : (f.comp fst).Homotopy (g.comp snd)`, which sends `(a, c)` to `(a, c, t ↦ H (t, (a, c)))`.
Such a homotopy exists because `B` is contractible. -/
def prodHomotopyEquiv [ContractibleSpace B]
    (H : (f.comp .fst).Homotopy (g.comp .snd)) : HomotopyPullback f g ≃ₕ A × C where
  toFun := (fst f g).prodMk (snd f g)
  invFun := lift .fst .snd H
  left_inv := by
    -- Both maps are lifts of `(fst f g, snd f g)`, along two homotopies between the same maps into
    -- the contractible space `B`; such homotopies are homotopic relative to their ends.
    let H' : (f.comp (fst f g)).Homotopy (g.comp (snd f g)) :=
      (H.compContinuousMap ((fst f g).prodMk (snd f g))).cast (by ext; simp) (by ext; simp)
    have hφ : (lift .fst .snd H).comp ((fst f g).prodMk (snd f g)) =
        lift (fst f g) (snd f g) H' := by
      ext x : 1; exact ext (by simp) (by simp) fun _ ↦ by simp [H']
    rw [hφ, ← lift_fst_snd_homotopy f g]
    exact lift_homotopic_lift (Homotopy.homotopic_of_contractibleSpace _ _)
  right_inv := by
    have : (ContinuousMap.fst.prodMk ContinuousMap.snd : C(A × C, A × C)) = .id _ := by
      ext <;> simp
    rw [prodMk_fst_snd_comp_lift, this]

@[simp]
theorem prodHomotopyEquiv_toFun [ContractibleSpace B] (H : (f.comp .fst).Homotopy (g.comp .snd)) :
    (prodHomotopyEquiv H).toFun = (fst f g).prodMk (snd f g) :=
  (rfl)

@[simp]
theorem prodHomotopyEquiv_invFun [ContractibleSpace B] (H : (f.comp .fst).Homotopy (g.comp .snd)) :
    (prodHomotopyEquiv H).invFun = lift .fst .snd H :=
  (rfl)

theorem prodHomotopyEquiv_apply [ContractibleSpace B] (H : (f.comp .fst).Homotopy (g.comp .snd))
    (x : HomotopyPullback f g) : prodHomotopyEquiv H x = (fst f g x, snd f g x) :=
  (rfl)

@[simp]
theorem prodHomotopyEquiv_symm_apply [ContractibleSpace B]
    (H : (f.comp .fst).Homotopy (g.comp .snd)) (x : A × C) :
    (prodHomotopyEquiv H).symm x = lift .fst .snd H x :=
  (rfl)

variable (f g) in
/-- Over a contractible base, the two projections `HomotopyPullback f g → A × C` form a weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_prodMk_fst_snd [ContractibleSpace B] :
    ((fst f g).prodMk (snd f g)).IsWeakHomotopyEquivalence :=
  (prodHomotopyEquiv (homotopic_of_contractibleSpace (f.comp .fst) (g.comp .snd)).some
    ).isWeakHomotopyEquivalence

/-- The homotopy pullback of contractible spaces is contractible. -/
instance [ContractibleSpace A] [ContractibleSpace B] [ContractibleSpace C] :
    ContractibleSpace (HomotopyPullback f g) :=
  (prodHomotopyEquiv (homotopic_of_contractibleSpace (f.comp .fst) (g.comp .snd)).some
    ).contractibleSpace

end TauCeti.HomotopyPullback

/-! ### Homotopy-commutative squares -/

namespace ContinuousMap.Homotopy

open TauCeti

variable {E B E' B' : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E']
  [TopologicalSpace B'] {α : C(E', E)} {p : C(E, B)} {p' : C(E', B')} {h : C(B', B)}

/-- **Product criterion over a contractible base.** If `B` is contractible, a homotopy-commutative
square `H : (p.comp α).Homotopy (h.comp p')` is homotopy-cartesian if and only if
`(α, p') : E' → E × B'` is a weak homotopy equivalence. -/
theorem isHomotopyCartesian_iff_prodMk [ContractibleSpace B]
    (H : (p.comp α).Homotopy (h.comp p')) :
    H.IsHomotopyCartesian ↔ (α.prodMk p').IsWeakHomotopyEquivalence := by
  rw [isHomotopyCartesian_iff,
    ← (HomotopyPullback.isWeakHomotopyEquivalence_prodMk_fst_snd p h).postcomp_iff,
    HomotopyPullback.prodMk_fst_snd_comp_lift]

/-- The map from the source corner `E'` of a homotopy-commutative square
`H : (p.comp α).Homotopy (h.comp p')` to the homotopy fibre of `p` over `h b'` induced by a
nullhomotopy `K` of `p'` to `b'`. It sends `e'` to `α e'` with the path from `p (α e')` to `h b'`
that follows `H` at `e'` and then the image under `h` of `K` at `e'`
(`ContinuousMap.Homotopy.toMappingPathFiber_val_snd_apply`). -/
noncomputable def toMappingPathFiber (H : (p.comp α).Homotopy (h.comp p')) {b' : B'}
    (K : p'.Homotopy (const E' b')) : C(E', MappingPathFiber p (h b')) :=
  (H.mappingPathFiberSqMap b').comp
    ((MappingPathFiber.liftEquivHomotopy p' b' (.id E')).symm (K.cast (comp_id p').symm rfl)).val

@[simp]
theorem toMappingPathFiber_val_fst (H : (p.comp α).Homotopy (h.comp p')) {b' : B'}
    (K : p'.Homotopy (const E' b')) (e' : E') : (H.toMappingPathFiber K e').val.1 = α e' := by
  simp [toMappingPathFiber]

/-- The path that `H.toMappingPathFiber K` attaches to `e'` traces the homotopy `H` followed by the
image of `K` under `h`, at `e'`. -/
@[simp]
theorem toMappingPathFiber_val_snd_apply (H : (p.comp α).Homotopy (h.comp p')) {b' : B'}
    (K : p'.Homotopy (const E' b')) (e' : E') (t : I) :
    (H.toMappingPathFiber K e').val.2 t = (H.trans ((Homotopy.refl h).comp K)) (t, e') := by
  -- The lift attached to `K` has at `e'` the path `t ↦ K (t, e')`.
  have hK (x : I) : (((MappingPathFiber.liftEquivHomotopy p' b' (.id E')).symm
      (K.cast (comp_id p').symm rfl)).val e').val.2 x = K (x, e') :=
    (MappingPathFiber.Lift.path_apply _ _ _).symm.trans
      (DFunLike.congr_fun (MappingPathFiber.path_liftEquivHomotopy_symm _ e') x)
  simp only [toMappingPathFiber, ContinuousMap.comp_apply, mappingPathFiberSqMap_val_snd_apply,
    Path.trans_apply, Homotopy.trans_apply]
  split_ifs
  · simp
  · -- `Path.map` applies `h` pointwise.
    exact congrArg h (hK _)

@[simp]
theorem proj_comp_toMappingPathFiber (H : (p.comp α).Homotopy (h.comp p')) {b' : B'}
    (K : p'.Homotopy (const E' b')) :
    (MappingPathFiber.proj p (h b')).comp (H.toMappingPathFiber K) = α := by
  ext; simp

/-- **Criterion over a contractible corner.** Let `H : (p.comp α).Homotopy (h.comp p')` be a
homotopy-commutative square whose corner `B'` is contractible, and let `K` be a nullhomotopy of
`p'` to a point `b'`. The square is homotopy-cartesian if and only if the induced map
`H.toMappingPathFiber K : E' → MappingPathFiber p (h b')` to the homotopy fibre of `p` over `h b'`
is a weak homotopy equivalence. -/
theorem isHomotopyCartesian_iff_toMappingPathFiber [ContractibleSpace B']
    (H : (p.comp α).Homotopy (h.comp p')) {b' : B'} (K : p'.Homotopy (const E' b')) :
    H.IsHomotopyCartesian ↔ (H.toMappingPathFiber K).IsWeakHomotopyEquivalence := by
  -- The lift attached to `K` is a section of the projection `MappingPathFiber p' b' → E'`, which is
  -- a homotopy equivalence because `B'` is contractible.
  rw [isHomotopyCartesian_iff_mappingPathFiber H b', toMappingPathFiber,
    (MappingPathFiber.isWeakHomotopyEquivalence_of_proj_comp_eq_id
      ((MappingPathFiber.liftEquivHomotopy p' b' (.id E')).symm _).property).precomp_iff]

end ContinuousMap.Homotopy

/-! ### Strictly commutative squares -/

namespace TauCeti

variable {E B E' B' : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E']
  [TopologicalSpace B'] {α : C(E', E)} {p : C(E, B)} {p' : C(E', B')} {h : C(B', B)}

/-- **Product criterion over a contractible base, strict squares.** If `B` is contractible, a
strictly commuting square `hcomm : p.comp α = h.comp p'` is homotopy-cartesian if and only if
`(α, p') : E' → E × B'` is a weak homotopy equivalence. -/
theorem isHomotopyCartesian_iff_prodMk [ContractibleSpace B] (hcomm : p.comp α = h.comp p') :
    IsHomotopyCartesian hcomm ↔ (α.prodMk p').IsWeakHomotopyEquivalence := by
  rw [isHomotopyCartesian_iff_homotopy, ContinuousMap.Homotopy.isHomotopyCartesian_iff_prodMk]

/-- **Criterion over a contractible corner, strict squares.** Let `hcomm : p.comp α = h.comp p'`
be a strictly commuting square whose corner `B'` is contractible, and let `K` be a nullhomotopy of
`p'` to a point `b'`. The square is homotopy-cartesian if and only if the map
`E' → MappingPathFiber p (h b')` induced by `K` and the constant homotopy of the square is a weak
homotopy equivalence. -/
theorem isHomotopyCartesian_iff_toMappingPathFiber [ContractibleSpace B']
    (hcomm : p.comp α = h.comp p') {b' : B'} (K : p'.Homotopy (const E' b')) :
    IsHomotopyCartesian hcomm ↔ (((Homotopy.refl (p.comp α)).cast rfl hcomm).toMappingPathFiber
      K).IsWeakHomotopyEquivalence :=
  (isHomotopyCartesian_iff_homotopy hcomm).trans
    (Homotopy.isHomotopyCartesian_iff_toMappingPathFiber _ K)

/-- **Criterion over a contractible corner, for a chosen section.** Let
`hcomm : p.comp α = h.comp p'` be a strictly commuting square whose corner `B'` is contractible, and
let `s` be a section of the projection `MappingPathFiber p' b' → E'`, that is, a choice of paths
from the points `p' e'` to `b'`. The square is homotopy-cartesian if and only if the composite of
`s` and of the map `MappingPathFiber p' b' → MappingPathFiber p b` induced by the square, where
`b = h b'`, is a weak homotopy equivalence. -/
theorem isHomotopyCartesian_iff_map_comp_of_section [ContractibleSpace B']
    (hcomm : p.comp α = h.comp p') {b' : B'} {s : C(E', MappingPathFiber p' b')}
    (hs : (MappingPathFiber.proj p' b').comp s = .id E') {b : B} (hb : h b' = b) :
    IsHomotopyCartesian hcomm ↔
      ((MappingPathFiber.map α h hcomm.symm hb).comp s).IsWeakHomotopyEquivalence := by
  subst hb
  rw [isHomotopyCartesian_iff_mappingPathFiber hcomm b',
    (MappingPathFiber.isWeakHomotopyEquivalence_of_proj_comp_eq_id hs).precomp_iff]

/-- **Criterion over a one-point corner.** Let `hcomm : p.comp α = h.comp p'` be a strictly
commuting square whose corner `B'` is a point, with image `b` in `B`. The square is
homotopy-cartesian if and only if the map `g : E' → MappingPathFiber p b` given by `α` and constant
paths is a weak homotopy equivalence. -/
theorem isHomotopyCartesian_iff_of_subsingleton [Nonempty B'] [Subsingleton B']
    (hcomm : p.comp α = h.comp p') {b : B} (hb : ∀ b', h b' = b) {g : C(E', MappingPathFiber p b)}
    (hg : ∀ e', (g e').val = (α e', const I b)) :
    IsHomotopyCartesian hcomm ↔ g.IsWeakHomotopyEquivalence := by
  obtain ⟨b'⟩ := ‹Nonempty B'›
  obtain rfl := hb b'
  have hp' : p' = const E' b' := ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _
  have : Unique B' := { default := b', uniq := fun _ ↦ Subsingleton.elim _ _ }
  rw [isHomotopyCartesian_iff_toMappingPathFiber hcomm ((Homotopy.refl _).cast rfl hp')]
  convert Iff.rfl using 2
  refine ContinuousMap.ext fun e' ↦ Subtype.ext ((hg e').trans (Prod.ext (by simp) ?_))
  ext t
  have he : p (α e') = h b' := (DFunLike.congr_fun hcomm e').trans (hb _)
  simp [Homotopy.trans_apply, he, hb]

end TauCeti

/-! ### Commutative squares in `TopCat` -/

namespace CategoryTheory.CommSq

variable {E B E' B' : _root_.TopCat.{u}} {α : E' ⟶ E} {p' : E' ⟶ B'} {p : E ⟶ B} {h : B' ⟶ B}

/-- **Product criterion over a contractible base, in `TopCat`.** If `B` is contractible, a
commutative square `sq : CommSq α p' p h` is homotopy-cartesian if and only if
`(α, p') : E' → E × B'` is a weak homotopy equivalence. -/
theorem isHomotopyCartesian_iff_prodMk [ContractibleSpace B] (sq : CommSq α p' p h) :
    sq.IsHomotopyCartesian ↔ (α.hom.prodMk p'.hom).IsWeakHomotopyEquivalence :=
  (isHomotopyCartesian_iff sq).trans (TauCeti.isHomotopyCartesian_iff_prodMk sq.hom_comp_eq)

/-- **Criterion over a contractible corner, in `TopCat`.** Let `sq : CommSq α p' p h` be a
commutative square whose corner `B'` is contractible, and let `K` be a nullhomotopy of `p'` to a
point `b'`. The square is homotopy-cartesian if and only if the map
`E' → MappingPathFiber p (h b')` induced by `K` and the constant homotopy of the square is a weak
homotopy equivalence. -/
theorem isHomotopyCartesian_iff_toMappingPathFiber [ContractibleSpace B'] (sq : CommSq α p' p h)
    {b' : B'} (K : p'.hom.Homotopy (ContinuousMap.const E' b')) :
    sq.IsHomotopyCartesian ↔ (((ContinuousMap.Homotopy.refl (p.hom.comp α.hom)).cast rfl
      sq.hom_comp_eq).toMappingPathFiber K).IsWeakHomotopyEquivalence :=
  (isHomotopyCartesian_iff sq).trans
    (TauCeti.isHomotopyCartesian_iff_toMappingPathFiber sq.hom_comp_eq K)

end CategoryTheory.CommSq
