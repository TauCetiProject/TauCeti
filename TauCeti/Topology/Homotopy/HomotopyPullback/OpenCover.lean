/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
import TauCeti.AlgebraicTopology.Homotopy.Relative.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Iterated.Basic
import TauCeti.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# Homotopy-cartesian squares over a union of open sets

Let `p : E → B` be a continuous map and let `A ⊆ A'` be subsets of `B`. The restrictions of `p` form
a commutative square (`ContinuousMap.restrictPreimage_comp_inclusion`)

```
p⁻¹(A) ----> p⁻¹(A')
  |            |
  v            v
  A  ------->  A'
```

which is homotopy-cartesian when `p⁻¹(A)` is the homotopy pullback of `p⁻¹(A')` along `A → A'`. This
file proves two ways of enlarging `A'`.

* If `U` and `V` are open and the squares for `U ∩ V ⊆ U` and `U ∩ V ⊆ V` are homotopy-cartesian,
  so are the squares for `U ⊆ U ∪ V` and `V ⊆ U ∪ V`
  (`TauCeti.isHomotopyCartesian_restrictPreimage_union_left`,
  `TauCeti.isHomotopyCartesian_restrictPreimage_union_right`).
* The square for `A ⊆ A'` is homotopy-cartesian if every compact subset of `A'` lies in some `S`
  with `A ⊆ S ⊆ A'` such that the square for `A ⊆ S` is homotopy-cartesian
  (`TauCeti.isHomotopyCartesian_restrictPreimage_of_forall_isCompact`).

The first statement is the comparison of the relative homotopy groups of excisive triads, for the
map of triads `(p⁻¹(U ∪ V); p⁻¹(U), p⁻¹(V)) → (U ∪ V; U, V)`: a square of this kind is
homotopy-cartesian exactly when `p` induces isomorphisms from the relative homotopy groups of
`(p⁻¹(A'), p⁻¹(A))` to those of `(A', A)`, with the usual clause on path components.

## The proof

A mapping path of `p` is a point `x` of `E` with a path in `B` starting at `p x`. The square for
`A ⊆ A'` is homotopy-cartesian exactly when the mapping paths in `A` are weakly equivalent to the
mapping paths in `A'` which end in `A`. For `U ⊆ U ∪ V` one therefore has to deform a disk of
mapping paths in `U ∪ V` ending in `U`, with paths in `U` over the boundary, to a disk of mapping
paths in `U`. By compactness the disk can be triangulated, and the time interval subdivided by
`0 = τ₀ < τ₁ < ⋯ < τₘ = 1`, so that over each simplex and during each `[τⱼ, τⱼ₊₁]` the paths stay in
`U` or stay in `V`. This gives subcomplexes `S₀ j` and `S₁ j` covering the disk for each `j`. By
induction on `j` the disk is deformed so that all the paths over `S₀ j` stay in `U`, and those over
`S₁ j` stay in `V`, from time `0` to time `τⱼ₊₁`. At the last step `S₀` is the whole disk.

In the inductive step, the initial segments of the paths over `S₀ (j + 1) ∩ S₁ j` lie in `V` and end
in `U ∩ V`, so by hypothesis and the compression lemma they can be deformed into `U ∩ V`; likewise
over `S₀ j ∩ S₁ (j + 1)`. The homotopy extension property of subcomplexes extends the deformation to
the disk. It moves the points `p x` and the end points of the initial segments. To join them to the
rest of the paths, which does not move, one runs back along the track of the end point.

## References

* A. Dold and R. Thom, *Quasifaserungen und unendliche symmetrische Produkte*, Annals of
  Mathematics **67** (1958), 239–281.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.K, Proposition 4K.1 and Lemma 4K.3.
* J. P. May, *Weak equivalences and quasifibrations*, in: Groups of Self-Equivalences and Related
  Topics, Lecture Notes in Mathematics 1425, Springer, 1990, 91–101.
-/

open Set Topology Topology.RelCWComplex
open scoped unitInterval

universe u v

namespace TauCeti

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-! ### Mapping paths with prescribed values -/

variable (p) in
/-- The mapping paths of `p` which stay in `A'` and end in `A`. -/
private def pathsTo (A A' : Set B) : Set (MappingPathSpace p) :=
  {q | (∀ t, q.val.2 t ∈ A') ∧ q.val.2 1 ∈ A}

variable (p) in
/-- The mapping paths of `p` which stay in `A`. -/
private def pathsIn (A : Set B) : Set (MappingPathSpace p) :=
  {q | ∀ t, q.val.2 t ∈ A}

private theorem pathsIn_subset_pathsTo {A A' : Set B} (h : A ⊆ A') :
    pathsIn p A ⊆ pathsTo p A A' := fun _ hq ↦ ⟨fun t ↦ h (hq t), hq 1⟩

private theorem isOpen_pathsIn {A : Set B} (hA : IsOpen A) : IsOpen (pathsIn p A) := by
  have := (ContinuousMap.isOpen_setOfPred_mapsTo (X := I) (Y := B) isCompact_univ hA).preimage
    (f := fun q : MappingPathSpace p ↦ q.val.2) (by fun_prop)
  simpa [pathsIn, MapsTo, preimage] using this

/-- A family of points of `E`, with a path in `B` from the image of each, as a map to the mapping
path space. -/
private def mkPaths {X : Type*} [TopologicalSpace X] (x : C(X, E)) (γ : C(X × I, B))
    (h : ∀ z, γ (z, 0) = p (x z)) : C(X, MappingPathSpace p) :=
  ⟨fun z ↦ ⟨(x z, γ.curry z), h z⟩, by fun_prop⟩

private theorem mkPaths_val_snd {X : Type*} [TopologicalSpace X] (x : C(X, E)) (γ : C(X × I, B))
    (h : ∀ z, γ (z, 0) = p (x z)) (z : X) (t : I) : (mkPaths x γ h z).val.2 t = γ (z, t) := rfl

private theorem continuous_path_apply {X : Type*} [TopologicalSpace X]
    {f : X → MappingPathSpace p} (hf : Continuous f) {t : X → I} (ht : Continuous t) :
    Continuous fun z ↦ (f z).val.2 (t z) := by
  fun_prop

/-! ### Homotopy-cartesian squares through mapping paths -/

section Comparison

variable {A A' : Set B} (h : A ⊆ A')

/-- The homotopy pullback of `p⁻¹(A') → A'` along the inclusion of `A` consists of the mapping
paths of `p` which stay in `A'` and end in `A`. -/
private def homotopyPullbackHomeomorph :
    HomotopyPullback (p.restrictPreimage A') (.inclusion h) ≃ₜ pathsTo p A A' where
  toFun q := ⟨⟨(q.val.1, (ContinuousMap.subtypeVal A').comp q.val.2.2),
    congrArg Subtype.val q.property.1⟩, fun t ↦ (q.val.2.2 t).property, by
      have := congrArg Subtype.val q.property.2
      exact mem_of_eq_of_mem this q.val.2.1.property⟩
  invFun q := ⟨(⟨q.val.val.1, by
      have := q.property.1 0
      rwa [q.val.property] at this⟩, ⟨q.val.val.2 1, q.property.2⟩,
      ⟨fun t ↦ ⟨q.val.val.2 t, q.property.1 t⟩, by fun_prop⟩),
    Subtype.ext q.val.property, rfl⟩
  left_inv q := by
    refine HomotopyPullback.ext (by simp) (Subtype.ext ?_) fun _ ↦ by simp
    simpa using congrArg Subtype.val q.property.2
  right_inv q := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (.prodMk (by fun_prop) (.prodMk (by fun_prop) ?_)) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ (.subtype_mk ?_ _)
    exact continuous_path_apply (continuous_subtypeVal.comp continuous_fst) continuous_snd

private theorem homotopyPullbackHomeomorph_apply_val_val
    (q : HomotopyPullback (p.restrictPreimage A') (.inclusion h)) :
    (homotopyPullbackHomeomorph h q).val.val =
      ((q.val.1 : E), (ContinuousMap.subtypeVal A').comp q.val.2.2) :=
  rfl

/-- The points of `p⁻¹(A)`, as constant mapping paths in `A`. -/
private def constantPaths : C(p ⁻¹' A, {q : pathsTo p A A' | q.val ∈ pathsIn p A}) :=
  have he (e : p ⁻¹' A) : MappingPathSpace.incl p e ∈ pathsIn p A := fun _ ↦ by
    rw [MappingPathSpace.incl_val]
    exact e.property
  ⟨fun e ↦ ⟨⟨MappingPathSpace.incl p e, pathsIn_subset_pathsTo h (he e)⟩, he e⟩, by fun_prop⟩

private theorem isWeakHomotopyEquivalence_constantPaths :
    (constantPaths (p := p) h).IsWeakHomotopyEquivalence := by
  let r : C({q : pathsTo p A A' | q.val ∈ pathsIn p A}, p ⁻¹' A) :=
    ⟨fun q ↦ ⟨q.val.val.val.1, by
      have := q.property 0
      rwa [q.val.val.property] at this⟩, by fun_prop⟩
  have hmem (s : I) (q : {q : pathsTo p A A' | q.val ∈ pathsIn p A}) :
      MappingPathSpace.shrinkHomotopy p (s, q.val.val) ∈ pathsIn p A := fun t ↦ by
    simpa using q.property (s * t)
  let e : ContinuousMap.HomotopyEquiv (p ⁻¹' A) {q : pathsTo p A A' | q.val ∈ pathsIn p A} :=
    { toFun := constantPaths h
      invFun := r
      left_inv := by
        convert ContinuousMap.Homotopic.refl _
        ext e
        simp [r, constantPaths]
      right_inv := ⟨
        { toFun x := ⟨⟨_, pathsIn_subset_pathsTo h (hmem x.1 x.2)⟩, hmem x.1 x.2⟩
          continuous_toFun := by fun_prop
          map_zero_left q := Subtype.ext <| Subtype.ext <| by
            simp [constantPaths, r]
          map_one_left q := Subtype.ext <| Subtype.ext <| by simp }⟩ }
  exact e.isWeakHomotopyEquivalence

/-- The restriction square of `p` for `A ⊆ A'` is homotopy-cartesian exactly when the mapping paths
in `A` are weakly equivalent to the mapping paths in `A'` which end in `A`. -/
private theorem isHomotopyCartesian_iff_pathsIn :
    IsHomotopyCartesian (p.restrictPreimage_comp_inclusion h) ↔
      (ContinuousMap.subtypeVal
        {q : pathsTo p A A' | q.val ∈ pathsIn p A}).IsWeakHomotopyEquivalence := by
  have key : (homotopyPullbackHomeomorph h).toContinuousMap.comp
      (HomotopyPullback.liftStrict (p.restrictPreimage_comp_inclusion h)) =
        (ContinuousMap.subtypeVal {q : pathsTo p A A' | q.val ∈ pathsIn p A}).comp
          (constantPaths h) := by
    refine ContinuousMap.ext fun e ↦ Subtype.ext <| Subtype.ext ?_
    have he := HomotopyPullback.liftStrict_val (p.restrictPreimage_comp_inclusion h) e
    simp only [ContinuousMap.comp_apply, constantPaths, ContinuousMap.coe_mk,
      ContinuousMap.subtypeVal_apply, MappingPathSpace.incl_val]
    refine (homotopyPullbackHomeomorph_apply_val_val h _).trans ?_
    rw [he]
    rfl
  rw [isHomotopyCartesian_iff,
    ← (homotopyPullbackHomeomorph h).isWeakHomotopyEquivalence.postcomp_iff, key,
    (isWeakHomotopyEquivalence_constantPaths h).precomp_iff]

end Comparison

/-- **Compression of mapping paths.** If the restriction square of `p` for `A ⊆ A'` is
homotopy-cartesian, a family of mapping paths in `A'` ending in `A`, indexed by a relative CW
complex over whose base the paths stay in `A`, can be deformed, relative to the base and through
such paths, to a family of mapping paths in `A`. -/
private theorem exists_compression {A A' : Set B} {h : A ⊆ A'}
    (hA : IsHomotopyCartesian (p.restrictPreimage_comp_inclusion h)) {X : Type*}
    [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
    (f : C(C, MappingPathSpace p)) (hf : ∀ c, f c ∈ pathsTo p A A')
    (hD : ∀ c : C, (c : X) ∈ D → f c ∈ pathsIn p A) :
    ∃ H : C(I × C, MappingPathSpace p), (∀ c, H (0, c) = f c) ∧
      (∀ s c, H (s, c) ∈ pathsTo p A A') ∧ (∀ c, H (1, c) ∈ pathsIn p A) ∧
      ∀ s (c : C), (c : X) ∈ D → H (s, c) = f c := by
  obtain ⟨g, ⟨H⟩, hg⟩ := ((isHomotopyCartesian_iff_pathsIn h).1 hA).exists_homotopicRel_range_subset
    (C := C) (D := D) ⟨fun c ↦ ⟨f c, hf c⟩, by fun_prop⟩ hD
  refine ⟨⟨fun q ↦ (H q).val, by fun_prop⟩, fun c ↦ ?_, fun s c ↦ (H (s, c)).property,
    fun c ↦ ?_, fun s c hc ↦ ?_⟩
  · simp
  · simpa using hg ⟨c, rfl⟩
  · simpa using congrArg Subtype.val (H.eq_fst s hc)

/-! ### Reparametrizing a deformation of initial segments -/

/-- The initial segments `t ↦ (k z)(t τ)` of a family `k` of mapping paths, up to time `τ`. -/
private def initialSegment {Z : Type*} [TopologicalSpace Z] (τ : I)
    (k : C(Z, MappingPathSpace p)) : C(Z, MappingPathSpace p) :=
  mkPaths ⟨fun z ↦ (k z).val.1, by fun_prop⟩
    ⟨fun q ↦ (k q.1).val.2 (q.2 * τ), continuous_path_apply (by fun_prop) (by fun_prop)⟩
    fun z ↦ by simpa using (k z).property

private theorem initialSegment_val_fst {Z : Type*} [TopologicalSpace Z] (τ : I)
    (k : C(Z, MappingPathSpace p)) (z : Z) : (initialSegment τ k z).val.1 = (k z).val.1 := rfl

private theorem initialSegment_val_snd {Z : Type*} [TopologicalSpace Z] (τ : I)
    (k : C(Z, MappingPathSpace p)) (z : Z) (t : I) :
    (initialSegment τ k z).val.2 t = (k z).val.2 (t * τ) := mkPaths_val_snd ..

/-- **Deforming initial segments of paths, keeping the rest.** Let `G` be a homotopy of the family
of the initial segments, up to time `τ`, of a family `k` of mapping paths. There is a homotopy `K`
of `k` which does not move the paths after time `τ`, and whose points and values before time `τ` are
those of `G`: at time `s` it runs along the path of `G` at time `s`, and then back along the track
of its end point. -/
private theorem exists_homotopy_splice {Z : Type*} [TopologicalSpace Z] {τ : I} (hτ : 0 < τ)
    (k : C(Z, MappingPathSpace p)) (G : C(I × Z, MappingPathSpace p))
    (hG : ∀ z, G (0, z) = initialSegment τ k z) :
    ∃ K : C(I × Z, MappingPathSpace p), (∀ z, K (0, z) = k z) ∧
      (∀ s z t, τ ≤ t → (K (s, z)).val.2 t = (k z).val.2 t) ∧
      (∀ s z t, t ≤ τ → ∃ r u, (K (s, z)).val.2 t = (G (r, z)).val.2 u) ∧
      ∀ z t, t ≤ τ → ∃ r u, (r = 1 ∨ u = 1) ∧ (K (1, z)).val.2 t = (G (r, z)).val.2 u := by
  have hτ' : (0 : ℝ) < τ := hτ
  have hG' (z : Z) (t : I) : (G (0, z)).val.2 t = (k z).val.2 (t * τ) := by
    rw [hG, initialSegment_val_snd]
  -- `a s t` and `b s t` are the homotopy time and the path time at which `G` is evaluated.
  let a (s t : I) : I := projIcc 0 1 zero_le_one (min (s : ℝ) ((1 - t / τ) * (1 + s)))
  let b (s t : I) : I := projIcc 0 1 zero_le_one (t / τ * (1 + s))
  have ha : Continuous fun q : I × I ↦ a q.1 q.2 := by fun_prop
  have hb : Continuous fun q : I × I ↦ b q.1 q.2 := by fun_prop
  have ha0 (s : I) : a s 0 = s := by simp [a]
  have hb0 (s : I) : b s 0 = 0 := by simp [b]
  have haτ (s : I) : a s τ = 0 := by simp [a, hτ'.ne', min_eq_right s.property.1]
  have hbτ (s : I) : b s τ = 1 := by simpa [b, hτ'.ne'] using s.property.1
  let γ : (I × Z) × I → B := fun q ↦ if q.2 ≤ τ then
    (G (a q.1.1 q.2, q.1.2)).val.2 (b q.1.1 q.2) else (k q.1.2).val.2 q.2
  have hγ : Continuous γ := by
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const ?_
    · exact continuous_path_apply (G.continuous.comp <| .prodMk
        (ha.comp <| .prodMk (by fun_prop) (by fun_prop)) (by fun_prop))
        (hb.comp <| .prodMk (by fun_prop) (by fun_prop))
    · exact continuous_path_apply (by fun_prop) (by fun_prop)
    · rintro ⟨⟨s, z⟩, t⟩ rfl
      simp [haτ, hbτ, hG']
  refine ⟨mkPaths ⟨fun q ↦ (G q).val.1, by fun_prop⟩ ⟨γ, hγ⟩ fun ⟨s, z⟩ ↦ ?_, fun z ↦ ?_,
    fun s z t ht ↦ ?_, fun s z t ht ↦ ⟨a s t, b s t, (mkPaths_val_snd ..).trans (ite_eq_left ht)⟩,
    fun z t ht ↦ ⟨a 1 t, b 1 t, ?_, (mkPaths_val_snd ..).trans (ite_eq_left ht)⟩⟩
  · exact (ite_eq_left hτ.le).trans (by simpa [ha0, hb0] using (G (s, z)).property)
  · refine Subtype.ext (Prod.ext ((congrArg (·.val.1) (hG z)).trans
      (initialSegment_val_fst τ k z)) (ContinuousMap.ext fun t ↦ ?_))
    rw [mkPaths_val_snd, ContinuousMap.coe_mk]
    by_cases ht : t ≤ τ
    · have h1 : (t : ℝ) / τ ≤ 1 := (div_le_one hτ').2 ht
      have h0 : 0 ≤ (t : ℝ) / τ := div_nonneg t.property.1 hτ'.le
      have hat : a 0 t = 0 := by simp [a, min_eq_left (sub_nonneg.2 h1)]
      have hbt : b 0 t * τ = t := by
        ext
        simp [b, coe_projIcc, min_eq_right h1, max_eq_right h0, hτ'.ne']
      simp [γ, ht, hat, hG', hbt]
    · simp [γ, ht]
  · rw [mkPaths_val_snd, ContinuousMap.coe_mk]
    rcases ht.eq_or_lt with rfl | ht
    · simp [γ, haτ, hbτ, hG']
    · simp [γ, ht.not_ge]
  · rcases le_total ((t : ℝ) / τ) (1 / 2) with h | h
    · refine .inl (projIcc_of_right_le _ (le_min le_rfl ?_))
      simp only [Icc.coe_one]
      linarith
    · refine .inr (projIcc_of_right_le _ ?_)
      simp only [Icc.coe_one]
      linarith

/-! ### Enlarging the region over which paths stay in `A` -/

section Step

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)]

/-- Let `F ≤ L ≤ S` be subcomplexes, and let `f` be a family over `S` of mapping paths in `A'`,
which end in `A` over `L` and stay in `A` over `F`. If the restriction square of `p` for `A ⊆ A'` is
homotopy-cartesian, `f` can be deformed in the paths in `A'`, relative to `F`, so that the paths
over `L` always end in `A` and finally stay in `A`. -/
private theorem exists_compression_subcomplex {A A' : Set B} {h : A ⊆ A'}
    (hA : IsHomotopyCartesian (p.restrictPreimage_comp_inclusion h))
    {F L S : Subcomplex (univ : Set Z)} (hFL : F ≤ L) (hLS : L ≤ S)
    (f : C((S : Set Z), MappingPathSpace p)) (hf : ∀ z, f z ∈ pathsIn p A')
    (hL : ∀ z : (S : Set Z), (z : Z) ∈ L → (f z).val.2 1 ∈ A)
    (hF : ∀ z : (S : Set Z), (z : Z) ∈ F → f z ∈ pathsIn p A) :
    ∃ G : C(I × (S : Set Z), MappingPathSpace p), (∀ z, G (0, z) = f z) ∧
      (∀ s z, G (s, z) ∈ pathsIn p A') ∧
      (∀ s (z : (S : Set Z)), (z : Z) ∈ L → (G (s, z)).val.2 1 ∈ A) ∧
      (∀ z : (S : Set Z), (z : Z) ∈ L → G (1, z) ∈ pathsIn p A) ∧
      ∀ s (z : (S : Set Z)), (z : Z) ∈ F → G (s, z) = f z := by
  let _ := (Subcomplex.ofLE hFL).relCWComplex
  let ι : C((L : Set Z), (S : Set Z)) := .inclusion hLS
  obtain ⟨H, hH₀, hH, hH₁, hHF⟩ := exists_compression hA (C := (L : Set Z))
    (D := (Subcomplex.ofLE hFL : Set Z)) (f.comp ι)
    (fun z ↦ ⟨hf _, hL _ z.property⟩) fun z hz ↦ hF _ ((Subcomplex.coe_ofLE hFL).subset hz)
  -- Extend the deformation from `L` to `S`, in the mapping paths in `A'`.
  have hext := (Subcomplex.ofLE hLS).hasHomotopyExtensionProperty
  let c : C((Subtype.val ⁻¹' (Subcomplex.ofLE hLS : Set Z) : Set (S : Set Z)), (L : Set Z)) :=
    ⟨fun z ↦ ⟨z.val.val, by simpa using z.property⟩, by fun_prop⟩
  obtain ⟨G, hG₀, hG⟩ := hext.exists_extension_of_isClosed hext.isClosed
    (⟨fun z ↦ ⟨f z, hf z⟩, by fun_prop⟩ : C((S : Set Z), pathsIn p A'))
    ⟨fun q ↦ ⟨H (q.1, c q.2), (hH _ _).1⟩, by fun_prop⟩ fun z ↦ Subtype.ext (hH₀ _)
  have hGL (s : I) (z : (S : Set Z)) (hz : (z : Z) ∈ L) : (G (s, z)).val = H (s, ⟨z, hz⟩) :=
    congrArg Subtype.val (hG s ⟨z, by simpa using hz⟩)
  refine ⟨⟨fun q ↦ (G q).val, by fun_prop⟩, fun z ↦ congrArg Subtype.val (hG₀ z),
    fun s z ↦ (G (s, z)).property, fun s z hz ↦ ?_, fun z hz ↦ ?_, fun s z hz ↦ ?_⟩
  · simpa only [ContinuousMap.coe_mk, hGL s z hz] using (hH s ⟨z, hz⟩).2
  · simpa only [ContinuousMap.coe_mk, hGL 1 z hz] using hH₁ ⟨z, hz⟩
  · exact (hGL s z (hFL hz)).trans (hHF s ⟨z, hFL hz⟩ (by simpa using hz))

variable {U V : Set B}

/-- **One step.** Let `S₀ ≤ T₀` and `S₁ ≤ T₁` be subcomplexes of `Z`, with `S₀` and `S₁` covering
`Z`, and let `k` be a family of mapping paths which, up to time `τ`, stay in `U` over `S₀` and in
`V` over `S₁`, and which at time `τ` lie in `U` over `T₀` and in `V` over `T₁`. Then `k` can be
deformed, without moving the paths after time `τ` and keeping the first condition, so that up to
time `τ` the paths stay in `U` over `T₀` and in `V` over `T₁`. -/
private theorem exists_homotopy_step
    (hU : IsHomotopyCartesian
      (p.restrictPreimage_comp_inclusion (inter_subset_left : U ∩ V ⊆ U)))
    (hV : IsHomotopyCartesian
      (p.restrictPreimage_comp_inclusion (inter_subset_right : U ∩ V ⊆ V)))
    {S₀ S₁ T₀ T₁ : Subcomplex (univ : Set Z)} (hS : ∀ z, z ∈ S₀ ∨ z ∈ S₁) (h₀ : S₀ ≤ T₀)
    (h₁ : S₁ ≤ T₁) {τ : I} (hτ : 0 < τ) (k : C(Z, MappingPathSpace p))
    (hk₀ : ∀ z ∈ S₀, ∀ t ≤ τ, (k z).val.2 t ∈ U) (hk₁ : ∀ z ∈ S₁, ∀ t ≤ τ, (k z).val.2 t ∈ V)
    (hT₀ : ∀ z ∈ T₀, (k z).val.2 τ ∈ U) (hT₁ : ∀ z ∈ T₁, (k z).val.2 τ ∈ V) :
    ∃ K : C(I × Z, MappingPathSpace p), (∀ z, K (0, z) = k z) ∧
      (∀ s z t, τ ≤ t → (K (s, z)).val.2 t = (k z).val.2 t) ∧
      (∀ s, ∀ z ∈ S₀, ∀ t ≤ τ, (K (s, z)).val.2 t ∈ U) ∧
      (∀ s, ∀ z ∈ S₁, ∀ t ≤ τ, (K (s, z)).val.2 t ∈ V) ∧
      (∀ z ∈ T₀, ∀ t ≤ τ, (K (1, z)).val.2 t ∈ U) ∧
      ∀ z ∈ T₁, ∀ t ≤ τ, (K (1, z)).val.2 t ∈ V := by
  let k' := initialSegment τ k
  have hk'₁ (z : Z) : (k' z).val.2 1 = (k z).val.2 τ := by simp [k', initialSegment_val_snd]
  have hle (t : I) : t * τ ≤ τ := mul_le_of_le_one_left τ.property.1 t.property.2
  -- Deform the initial segments over `S₀` and over `S₁`, into `U ∩ V` over `T₀ ⊓ T₁`.
  obtain ⟨G₀, hG₀, hG₀S, hG₀T, hG₀₁, hG₀F⟩ := exists_compression_subcomplex hU
    (F := S₀ ⊓ S₁) (L := T₀ ⊓ T₁ ⊓ S₀) (S := S₀)
    (fun z hz ↦ ⟨⟨h₀ hz.1, h₁ hz.2⟩, hz.1⟩) (fun z hz ↦ hz.2) (k'.restrict _)
    (fun z t ↦ hk₀ z z.property _ (hle t))
    (fun z hz ↦ mem_of_eq_of_mem (hk'₁ z) ⟨hT₀ z hz.1.1, hT₁ z hz.1.2⟩)
    fun z hz t ↦ ⟨hk₀ z hz.1 _ (hle t), hk₁ z hz.2 _ (hle t)⟩
  obtain ⟨G₁, hG₁, hG₁S, hG₁T, hG₁₁, hG₁F⟩ := exists_compression_subcomplex hV
    (F := S₀ ⊓ S₁) (L := T₀ ⊓ T₁ ⊓ S₁) (S := S₁)
    (fun z hz ↦ ⟨⟨h₀ hz.1, h₁ hz.2⟩, hz.2⟩) (fun z hz ↦ hz.2) (k'.restrict _)
    (fun z t ↦ hk₁ z z.property _ (hle t))
    (fun z hz ↦ mem_of_eq_of_mem (hk'₁ z) ⟨hT₀ z hz.1.1, hT₁ z hz.1.2⟩)
    fun z hz t ↦ ⟨hk₀ z hz.1 _ (hle t), hk₁ z hz.2 _ (hle t)⟩
  obtain ⟨G, hGS₀, hGS₁⟩ := ContinuousMap.exists_prod_extension_of_isClosed S₀.closed S₁.closed
    (eq_univ_of_forall hS) G₀ G₁ fun s z hz₀ hz₁ ↦
      (hG₀F s ⟨z, hz₀⟩ ⟨hz₀, hz₁⟩).trans (hG₁F s ⟨z, hz₁⟩ ⟨hz₀, hz₁⟩).symm
  have hG (z : Z) : G (0, z) = k' z := by
    rcases hS z with hz | hz
    · rw [hGS₀ 0 z hz, hG₀, ContinuousMap.restrict_apply]
    · rw [hGS₁ 0 z hz, hG₁, ContinuousMap.restrict_apply]
  have hGT (z : Z) (hz₀ : z ∈ T₀) (hz₁ : z ∈ T₁) (r u : I) (hru : r = 1 ∨ u = 1) :
      (G (r, z)).val.2 u ∈ U ∩ V := by
    rcases hS z with hz | hz <;> rcases hru with rfl | rfl
    · exact hGS₀ 1 z hz ▸ hG₀₁ ⟨z, hz⟩ ⟨⟨hz₀, hz₁⟩, hz⟩ u
    · exact hGS₀ r z hz ▸ hG₀T r ⟨z, hz⟩ ⟨⟨hz₀, hz₁⟩, hz⟩
    · exact hGS₁ 1 z hz ▸ hG₁₁ ⟨z, hz⟩ ⟨⟨hz₀, hz₁⟩, hz⟩ u
    · exact hGS₁ r z hz ▸ hG₁T r ⟨z, hz⟩ ⟨⟨hz₀, hz₁⟩, hz⟩
  -- Splice the deformation of the initial segments with the rest of the paths.
  obtain ⟨K, hK₀, hKτ, hK, hK₁⟩ := exists_homotopy_splice hτ k G hG
  have hKS₀ (s : I) (z : Z) (hz : z ∈ S₀) (t : I) (ht : t ≤ τ) : (K (s, z)).val.2 t ∈ U := by
    obtain ⟨r, u, h⟩ := hK s z t ht
    rw [h, hGS₀ r z hz]
    exact hG₀S _ _ _
  have hKS₁ (s : I) (z : Z) (hz : z ∈ S₁) (t : I) (ht : t ≤ τ) : (K (s, z)).val.2 t ∈ V := by
    obtain ⟨r, u, h⟩ := hK s z t ht
    rw [h, hGS₁ r z hz]
    exact hG₁S _ _ _
  refine ⟨K, hK₀, hKτ, hKS₀, hKS₁, fun z hz t ht ↦ ?_, fun z hz t ht ↦ ?_⟩ <;>
    obtain ⟨r, u, hru, h⟩ := hK₁ z t ht
  · rcases hS z with hz' | hz'
    · exact hKS₀ 1 z hz' t ht
    · exact h ▸ (hGT z hz (h₁ hz') r u hru).1
  · rcases hS z with hz' | hz'
    · exact h ▸ (hGT z (h₀ hz') hz r u hru).2
    · exact hKS₁ 1 z hz' t ht

/-- **All steps.** Let `0 = τ 0 ≤ τ 1 ≤ ⋯` be times reaching `1` at the step `m`, and for every `j`
let `S₀ j` and `S₁ j` be subcomplexes covering `Z` over which a family `κ` of mapping paths stays in
`U`, respectively `V`, between the times `τ j` and `τ (j + 1)`. Suppose that `S₀ m` is all of `Z`.
Then `κ` can be deformed, through mapping paths in `U ∪ V` with the same end points and staying in
`U` over `⋂ j, S₀ j`, to a family of mapping paths in `U`. -/
private theorem exists_homotopicWith_pathsIn
    (hU : IsHomotopyCartesian
      (p.restrictPreimage_comp_inclusion (inter_subset_left : U ∩ V ⊆ U)))
    (hV : IsHomotopyCartesian
      (p.restrictPreimage_comp_inclusion (inter_subset_right : U ∩ V ⊆ V)))
    {τ : ℕ → I} (hτ : Monotone τ) (hτ₀ : τ 0 = 0) (hτ₁ : 0 < τ 1)
    {S₀ S₁ : ℕ → Subcomplex (univ : Set Z)} (hS : ∀ j z, z ∈ S₀ j ∨ z ∈ S₁ j)
    (κ : C(Z, MappingPathSpace p))
    (h₀ : ∀ j, ∀ z ∈ S₀ j, ∀ t ∈ Icc (τ j) (τ (j + 1)), (κ z).val.2 t ∈ U)
    (h₁ : ∀ j, ∀ z ∈ S₁ j, ∀ t ∈ Icc (τ j) (τ (j + 1)), (κ z).val.2 t ∈ V)
    {A : Set Z} (hA : ∀ j, ∀ z ∈ A, z ∈ S₀ j) (hκA : MapsTo κ A (pathsIn p U))
    (hκ : ∀ z, κ z ∈ pathsTo p U (U ∪ V)) (m : ℕ) :
    ∃ k : C(Z, MappingPathSpace p),
      κ.HomotopicWith k (fun f ↦ (∀ z, f z ∈ pathsTo p U (U ∪ V)) ∧ MapsTo f A (pathsIn p U)) ∧
      (∀ z t, τ m ≤ t → (k z).val.2 t = (κ z).val.2 t) ∧
      (∀ z ∈ S₀ m, ∀ t ≤ τ (m + 1), (k z).val.2 t ∈ U) ∧
      ∀ z ∈ S₁ m, ∀ t ≤ τ (m + 1), (k z).val.2 t ∈ V := by
  induction m with
  | zero =>
    exact ⟨κ, .refl _ ⟨hκ, hκA⟩, fun _ _ _ ↦ rfl,
      fun z hz t ht ↦ h₀ 0 z hz t ⟨hτ₀ ▸ t.property.1, ht⟩,
      fun z hz t ht ↦ h₁ 0 z hz t ⟨hτ₀ ▸ t.property.1, ht⟩⟩
  | succ m ih =>
    obtain ⟨k, hk, hkτ, hk₀, hk₁⟩ := ih
    have hT₀ : ∀ z ∈ S₀ m ⊔ S₀ (m + 1), (k z).val.2 (τ (m + 1)) ∈ U := by
      rintro z (hz | hz)
      · exact hk₀ z hz _ le_rfl
      · rw [hkτ z _ (hτ m.le_succ)]
        exact h₀ _ z hz _ ⟨le_rfl, hτ (m + 1).le_succ⟩
    have hT₁ : ∀ z ∈ S₁ m ⊔ S₁ (m + 1), (k z).val.2 (τ (m + 1)) ∈ V := by
      rintro z (hz | hz)
      · exact hk₁ z hz _ le_rfl
      · rw [hkτ z _ (hτ m.le_succ)]
        exact h₁ _ z hz _ ⟨le_rfl, hτ (m + 1).le_succ⟩
    obtain ⟨K, hK₀, hKτ, hKS₀, hKS₁, hKT₀, hKT₁⟩ := exists_homotopy_step hU hV (hS m)
      le_sup_left le_sup_left (hτ₁.trans_le (hτ (Nat.le_add_left 1 m))) k hk₀ hk₁ hT₀ hT₁
    have hkU : (∀ z, k z ∈ pathsTo p U (U ∪ V)) ∧ MapsTo k A (pathsIn p U) := by
      simpa using hk.some.prop 1
    let k' : C(Z, MappingPathSpace p) := ⟨fun z ↦ K (1, z), by fun_prop⟩
    have hK : k.HomotopicWith k'
        (fun f ↦ (∀ z, f z ∈ pathsTo p U (U ∪ V)) ∧ MapsTo f A (pathsIn p U)) := by
      refine ⟨⟨⟨K, hK₀, fun _ ↦ rfl⟩, fun s ↦ ⟨fun z ↦ ⟨fun t ↦ ?_, ?_⟩, fun z hz t ↦ ?_⟩⟩⟩
      · rcases le_total t (τ (m + 1)) with ht | ht
        · exact (hS m z).imp (hKS₀ s z · t ht) (hKS₁ s z · t ht)
        · exact mem_of_eq_of_mem (hKτ s z t ht) ((hkU.1 z).1 t)
      · exact mem_of_eq_of_mem (hKτ s z 1 le_top) (hkU.1 z).2
      · rcases le_total t (τ (m + 1)) with ht | ht
        · exact hKS₀ s z (hA m z hz) t ht
        · exact mem_of_eq_of_mem (hKτ s z t ht) (hkU.2 hz t)
    have hκk (z : Z) (t : I) (ht : τ (m + 1) ≤ t) : (k' z).val.2 t = (κ z).val.2 t :=
      (hKτ 1 z t ht).trans (hkτ z t ((hτ m.le_succ).trans ht))
    refine ⟨k', hk.trans hK, hκk, fun z hz t ht ↦ ?_, fun z hz t ht ↦ ?_⟩ <;>
      rcases le_total t (τ (m + 1)) with ht' | ht'
    · exact hKT₀ z (.inr hz) t ht'
    · exact mem_of_eq_of_mem (hκk z t ht') (h₀ _ z hz t ⟨ht', ht⟩)
    · exact hKT₁ z (.inr hz) t ht'
    · exact mem_of_eq_of_mem (hκk z t ht') (h₁ _ z hz t ⟨ht', ht⟩)

end Step

/-! ### Subdividing a disk of mapping paths -/

section Disk

open _root_.AbstractSimplicialComplex Metric

variable {U V : Set B} {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- The simplices over which a family of mapping paths, indexed by a realization, stays in `A`
during the time interval `J`. -/
private def stayingComplex (κ : C(Realization K, MappingPathSpace p)) (J : Set I) (A : Set B) :
    PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ ∀ x : Realization K, x.val.support ⊆ s → ∀ t ∈ J, (κ x).val.2 t ∈ A}
  isRelLowerSet_faces := fun _ hs ↦ ⟨hs.1, fun _ hr hne ↦ ⟨hne, fun x hx ↦ hs.2 x (hx.trans hr)⟩⟩

/-- **Subdividing a disk of mapping paths.** A family of mapping paths in `U ∪ V`, for `U` and `V`
open, indexed by a disk and staying in `U` over its boundary, can be indexed by a simplicial complex
and cut into finitely many time intervals such that, over every closed simplex and during each of
the intervals, the paths stay in `U` or they stay in `V`; the first holds for every simplex that
meets the boundary. -/
private theorem exists_subdivision (hU : IsOpen U) (hV : IsOpen V) {n : ℕ}
    (g : C(closedBall (0 : Fin n → ℝ) 1, MappingPathSpace p))
    (hg : ∀ x t, (g x).val.2 t ∈ U ∪ V)
    (hgU : ∀ x : closedBall (0 : Fin n → ℝ) 1, (x : Fin n → ℝ) ∈ sphere 0 1 → g x ∈ pathsIn p U) :
    ∃ (ι : Type) (K : AbstractSimplicialComplex ι)
      (θ : Realization K ≃ₜ closedBall (0 : Fin n → ℝ) 1) (τ : ℕ → I) (m : ℕ),
      Monotone τ ∧ τ 0 = 0 ∧ 0 < τ 1 ∧ (∀ j ≥ m, τ j = 1) ∧
      (∀ j (x : Realization K),
        x.val.support ∈ stayingComplex K (g.comp θ.toContinuousMap) (Icc (τ j) (τ (j + 1))) U ∨
        x.val.support ∈ stayingComplex K (g.comp θ.toContinuousMap) (Icc (τ j) (τ (j + 1))) V) ∧
      ∀ j (x : Realization K), (θ x : Fin n → ℝ) ∈ sphere 0 1 →
        x.val.support ∈ stayingComplex K (g.comp θ.toContinuousMap) (Icc (τ j) (τ (j + 1))) U := by
  -- A Lebesgue number of the cover of `I × Dⁿ` by the preimages of `U` and `V`.
  have hcont : Continuous fun q : I × closedBall (0 : Fin n → ℝ) 1 ↦ (g q.2).val.2 q.1 :=
    continuous_path_apply (by fun_prop) (by fun_prop)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (ι := Bool)
    (s := (univ : Set (I × closedBall (0 : Fin n → ℝ) 1)))
    (c := fun i ↦ (fun q ↦ (g q.2).val.2 q.1) ⁻¹' bif i then U else V) isCompact_univ
    (by rintro (_ | _); exacts [hV.preimage hcont, hU.preimage hcont])
    (fun q _ ↦ mem_iUnion.2 <| (hg q.2 q.1).elim (⟨true, ·⟩) (⟨false, ·⟩))
  let τ := Icc.addNSMul (zero_le_one : (0 : ℝ) ≤ 1) (δ / 2)
  obtain ⟨m, hm⟩ := Icc.addNSMul_eq_right (zero_le_one : (0 : ℝ) ≤ 1) (half_pos hδ)
  -- Triangulate the disk by simplices of radius less than `δ`, on which the paths stay in `U` if
  -- the simplex meets the boundary.
  let W : closedBall (0 : Fin n → ℝ) 1 × Bool → Set (closedBall (0 : Fin n → ℝ) 1) := fun i ↦
    ball i.1 δ ∩ bif i.2 then g ⁻¹' pathsIn p U else {x | (x : Fin n → ℝ) ∉ sphere 0 1}
  have hW (i) : IsOpen (W i) := by
    refine isOpen_ball.inter ?_
    rcases i with ⟨_, _ | _⟩
    · exact (isClosed_sphere.preimage continuous_subtypeVal).isOpen_compl
    · exact (isOpen_pathsIn hU).preimage g.continuous
  have hWcov : ⋃ i, W i = univ := eq_univ_of_forall fun x ↦ mem_iUnion.2 <| by
    by_cases hx : (x : Fin n → ℝ) ∈ sphere 0 1
    · exact ⟨(x, true), mem_ball_self hδ, hgU _ hx⟩
    · exact ⟨(x, false), mem_ball_self hδ, hx⟩
  obtain ⟨ι, K, θ, -, hθ⟩ := exists_homeomorph_closedBall_forall_exists_mem hW hWcov
  have hne (x : Realization K) : x.val.support.Nonempty :=
    K.isRelLowerSet_faces.prop_of_mem (support_mem K x)
  refine ⟨_, K, θ, τ, m, Icc.monotone_addNSMul _ (half_pos hδ).le,
    Subtype.ext (Icc.addNSMul_zero _), ?_, fun j hj ↦ Subtype.ext (hm j hj), fun j x ↦ ?_,
    fun j x hx ↦ ?_⟩
  · refine Subtype.coe_lt_coe.1 ?_
    simpa [τ, Icc.addNSMul, coe_projIcc] using hδ
  · obtain ⟨⟨c, b⟩, hi⟩ := hθ _ (support_mem K x)
    obtain ⟨i, hi'⟩ := hball (τ j, c) (mem_univ _)
    have key (y : Realization K) (hy : y.val.support ⊆ x.val.support) (t : I)
        (ht : t ∈ Icc (τ j) (τ (j + 1))) : (g (θ y)).val.2 t ∈ bif i then U else V := by
      refine hi' (show (t, θ y) ∈ _ from ?_)
      rw [← ball_prod_same]
      refine ⟨?_, (hi y hy).1⟩
      exact (Icc.abs_sub_addNSMul_le _ (half_pos hδ).le j ht).trans_lt (half_lt_self hδ)
    cases i
    · exact .inr ⟨hne x, key⟩
    · exact .inl ⟨hne x, key⟩
  · obtain ⟨⟨c, b⟩, hi⟩ := hθ _ (support_mem K x)
    refine ⟨hne x, fun y hy t _ ↦ ?_⟩
    cases b
    · exact absurd hx (hi x subset_rfl).2
    · exact (hi y hy).2 t

end Disk

/-! ### The theorem -/

open _root_.AbstractSimplicialComplex in
/-- **Homotopy-cartesian squares over a union of two open sets.** Let `U` and `V` be open subsets of
`B`. If `p⁻¹(U ∩ V)` is the homotopy pullback of both `p⁻¹(U)` and `p⁻¹(V)` along the inclusions of
`U ∩ V`, then `p⁻¹(U)` is the homotopy pullback of `p⁻¹(U ∪ V)` along `U → U ∪ V`. -/
public theorem isHomotopyCartesian_restrictPreimage_union_left {U V : Set B} (hU : IsOpen U)
    (hV : IsOpen V)
    (hUV : IsHomotopyCartesian
      (p.restrictPreimage_comp_inclusion (inter_subset_left : U ∩ V ⊆ U)))
    (hVU : IsHomotopyCartesian
      (p.restrictPreimage_comp_inclusion (inter_subset_right : U ∩ V ⊆ V))) :
    IsHomotopyCartesian (p.restrictPreimage_comp_inclusion (subset_union_left : U ⊆ U ∪ V)) := by
  refine (isHomotopyCartesian_iff_pathsIn _).2 <|
    ContinuousMap.isWeakHomotopyEquivalence_subtypeVal_of_forall_homotopicWith fun n g hg ↦ ?_
  obtain ⟨ι, K, θ, τ, m, hτ, hτ₀, hτ₁, hm, hK, hKU⟩ := exists_subdivision hU hV
    ((ContinuousMap.subtypeVal _).comp g) (fun x ↦ (g x).property.1) fun x hx ↦ hg hx
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let _ := K.realizationCWComplex
  let κ := ((ContinuousMap.subtypeVal _).comp g).comp θ.toContinuousMap
  have hκ (x : K.Realization) : κ x ∈ pathsTo p U (U ∪ V) := (g (θ x)).property
  have hne (x : K.Realization) : x.val.support.Nonempty :=
    K.isRelLowerSet_faces.prop_of_mem (support_mem K x)
  obtain ⟨k, ⟨H⟩, -, hk, -⟩ := exists_homotopicWith_pathsIn hUV hVU hτ hτ₀ hτ₁
    (S₀ := fun j ↦ K.realizationSubcomplex (stayingComplex K κ (Icc (τ j) (τ (j + 1))) U))
    (S₁ := fun j ↦ K.realizationSubcomplex (stayingComplex K κ (Icc (τ j) (τ (j + 1))) V))
    (fun j x ↦ (hK j x).imp (mem_realizationSubcomplex K).2 (mem_realizationSubcomplex K).2) κ
    (fun j x hx ↦ ((mem_realizationSubcomplex K).1 hx).2 x subset_rfl)
    (fun j x hx ↦ ((mem_realizationSubcomplex K).1 hx).2 x subset_rfl)
    (A := {x | (θ x : Fin n → ℝ) ∈ Metric.sphere 0 1})
    (fun j x hx ↦ (mem_realizationSubcomplex K).2 (hKU j x hx)) (fun x hx ↦ hg hx) hκ m
  -- At the last step all the paths stay in `U`.
  have hkU (x : K.Realization) : k x ∈ pathsIn p U := fun t ↦ by
    refine hk x ((mem_realizationSubcomplex K).2
      ⟨hne x, fun y _ t ht ↦ ?_⟩) t (le_of_le_of_eq le_top (hm _ m.le_succ).symm)
    rw [hm m le_rfl, hm _ m.le_succ, Icc_self, mem_singleton_iff] at ht
    exact ht ▸ (hκ y).2
  refine ⟨⟨fun x ↦ ⟨k (θ.symm x), pathsIn_subset_pathsTo subset_union_left (hkU _)⟩, by fun_prop⟩,
    ⟨⟨⟨⟨fun q ↦ ⟨H (q.1, θ.symm q.2), (H.prop q.1).1 _⟩, by fun_prop⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
      fun s x hx ↦ (H.prop s).2 (by simpa using hx)⟩⟩, ?_⟩
  · exact Subtype.ext ((H.apply_zero _).trans (by simp [κ]))
  · exact Subtype.ext (H.apply_one _)
  · rintro _ ⟨x, rfl⟩
    exact hkU _

/-- **Homotopy-cartesian squares over a union of two open sets**, for the second set: under the
hypotheses of `TauCeti.isHomotopyCartesian_restrictPreimage_union_left`, `p⁻¹(V)` is the homotopy
pullback of `p⁻¹(U ∪ V)` along `V → U ∪ V`. -/
public theorem isHomotopyCartesian_restrictPreimage_union_right {U V : Set B} (hU : IsOpen U)
    (hV : IsOpen V)
    (hUV : IsHomotopyCartesian
      (p.restrictPreimage_comp_inclusion (inter_subset_left : U ∩ V ⊆ U)))
    (hVU : IsHomotopyCartesian
      (p.restrictPreimage_comp_inclusion (inter_subset_right : U ∩ V ⊆ V))) :
    IsHomotopyCartesian (p.restrictPreimage_comp_inclusion (subset_union_right : V ⊆ U ∪ V)) := by
  have key {W S : Set B} (hW : W = V ∩ U) (hS : S = V ∪ U) (hWV : W ⊆ V) (hWU : W ⊆ U)
      (hVS : V ⊆ S) (h₁ : IsHomotopyCartesian (p.restrictPreimage_comp_inclusion hWV))
      (h₂ : IsHomotopyCartesian (p.restrictPreimage_comp_inclusion hWU)) :
      IsHomotopyCartesian (p.restrictPreimage_comp_inclusion hVS) := by
    subst hW hS
    exact isHomotopyCartesian_restrictPreimage_union_left hV hU h₁ h₂
  exact key (inter_comm U V) (union_comm U V) _ _ _ hVU hUV

/-- **Homotopy-cartesian squares are detected on compact subsets.** Let `A ⊆ A'` be subsets of `B`
such that every compact subset of `A'` lies in some `S`, with `A ⊆ S ⊆ A'`, for which `p⁻¹(A)` is
the homotopy pullback of `p⁻¹(S)` along `A → S`. Then `p⁻¹(A)` is the homotopy pullback of `p⁻¹(A')`
along `A → A'`. -/
public theorem isHomotopyCartesian_restrictPreimage_of_forall_isCompact {A A' : Set B}
    (h : A ⊆ A')
    (H : ∀ K ⊆ A', IsCompact K → ∃ (S : Set B) (hS : A ⊆ S), S ⊆ A' ∧ K ⊆ S ∧
      IsHomotopyCartesian (p.restrictPreimage_comp_inclusion hS)) :
    IsHomotopyCartesian (p.restrictPreimage_comp_inclusion h) := by
  refine (isHomotopyCartesian_iff_pathsIn _).2 <|
    ContinuousMap.isWeakHomotopyEquivalence_subtypeVal_of_forall_homotopicWith fun n g hg ↦ ?_
  -- The points on the paths of `g` form a compact set, so `g` is a disk of paths in some `S`.
  obtain ⟨S, hS, hSA, hgS, hcart⟩ := H
    (range fun q : I × Metric.closedBall (0 : Fin n → ℝ) 1 ↦ (g q.2).val.val.2 q.1)
    (range_subset_iff.2 fun q ↦ (g q.2).property.1 q.1)
    (isCompact_range (continuous_path_apply (by fun_prop) (by fun_prop)))
  have hgS' (x) : (g x).val ∈ pathsTo p A S :=
    ⟨fun t ↦ hgS ⟨(t, x), rfl⟩, (g x).property.2⟩
  obtain ⟨g', ⟨G⟩, hg'⟩ := ((isHomotopyCartesian_iff_pathsIn hS).1
    hcart).exists_homotopicRel_closedBall_range_subset ⟨fun x ↦ ⟨_, hgS' x⟩, by fun_prop⟩ hg
  let j : C(pathsTo p A S, pathsTo p A A') :=
    ⟨fun q ↦ ⟨q.val, fun t ↦ hSA (q.property.1 t), q.property.2⟩, by fun_prop⟩
  refine ⟨j.comp g', ⟨⟨⟨j.comp G.toContinuousMap, fun x ↦ ?_, fun x ↦ ?_⟩, fun s x hx ↦ ?_⟩⟩, ?_⟩
  · exact congrArg j (G.apply_zero x)
  · exact congrArg j (G.apply_one x)
  · have hG : (G (s, x)).val = (g x).val := congrArg Subtype.val (G.eq_fst s hx)
    exact mem_of_eq_of_mem (s := pathsIn p A) hG (hg hx)
  · rintro _ ⟨x, rfl⟩
    exact hg' ⟨x, rfl⟩

end TauCeti
