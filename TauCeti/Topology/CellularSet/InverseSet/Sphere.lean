/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CellularSet.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.Singular.JordanBrouwer
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Analysis.Normed.Module.Sphere
import TauCeti.Topology.CellularSet.InverseSet.Normed
import TauCeti.Topology.Separation.InvFunOn
import TauCeti.Topology.Sphere.Shrink
import TauCeti.Topology.Sphere.Stereographic

/-!
# Inverse sets of maps into spheres are cellular

Let `Q` be the closed unit ball of a finite-dimensional real normed space `E` of dimension `n`,
and let `f` map `Q` continuously into the unit sphere `Sⁿ` of a real normed space of dimension
`n + 1`. Suppose that the fibre `X = Q ∩ f⁻¹(y)` over some point `y` is nonempty and lies in the
open ball, and that `f` is injective on `Q \ X`: in M. Brown's terminology, `X` is the only
*inverse set* of `f`. Then `X` is cellular in `E`
(`TauCeti.isCellularSet_closedBall_inter_preimage`). This is Theorem 3 of Brown's proof of the
generalized Schoenflies theorem. Brown deduces from it that both inverse sets of a map of `Sⁿ` onto
itself with exactly two inverse sets are cellular (his Theorem 4,
`TauCeti.isCellularSet_preimage_singleton_of_injOn`); with the collapse of cellular sets
(`TauCeti.IsCellularSet.exists_collapse`) this identifies the closures of the complementary domains
of a bicollared sphere with cells (his Theorem 5,
`TauCeti.IsBicollar.exists_homeomorph_closure_connectedComponentIn_compl_range`).

Theorem 3 reduces to its version for maps between normed spaces of the same dimension,
`TauCeti.isCellularSet_closedBall_inter_preimage_of_finrank_eq`. The sphere `f(∂Q)` separates `Sⁿ`
by the Jordan–Brouwer theorem (`TauCeti.not_isPreconnected_compl_range_sphere`), while the open ball
is mapped onto a connected set disjoint from it, so `f(Q)` misses some point `p`. Reading
`Sⁿ \ {p}` in a stereographic chart turns `f` into a map of `Q` into `ℝⁿ` with the same only
inverse set.

For Theorem 4, let `g` map `Sⁿ` onto itself, injective off the fibres `A = g⁻¹(p)` and
`B = g⁻¹(q)`, `p ≠ q`. Choose `w` with `g w ∉ {p, q}`; a large closed ball `Q` in the stereographic
chart from `w` is a cell containing `B` in its interior. The point `g w` is not in `g(Q)`, so a
radial squeeze about `p` in the stereographic chart from `g w`
(`TauCeti.exists_continuousOn_injOn_mapsTo_sphere`) gives a map `k`, continuous and injective off
`g w`, which is the identity near `p` and pushes `g(Q)` off `q`. On `Q`, the map `g⁻¹ ∘ k ∘ g`,
extended by the identity near `A`, collapses `B` to the point `g⁻¹(k q)` and is injective
elsewhere. So `B` is the only inverse set of a map of the cell `Q` into `Sⁿ`, and Theorem 3
applies. The fibre `A` is cellular by exchanging `p` and `q`. This needs `n ≥ 1`; for `n = 0` the
sphere is a pair of points and `g` is injective, so both fibres are single points. It also uses
that the target is Euclidean, which `TauCeti.sphereHomeomorphOfFinrankEq` provides. If `g` is
injective off a single fibre, the theorem applies with any other point as `p`.

## Main results

* `TauCeti.isCellularSet_closedBall_inter_preimage`: **Brown's theorem on inverse sets**: the only
  inverse set of a map of an `n`-cell into `Sⁿ` is cellular.
* `TauCeti.isCellularSet_preimage_singleton_of_injOn`: **Brown's theorem on two inverse sets**:
  if a map of `Sⁿ` onto itself is injective off its fibres over `p` and `q`, its fibre over
  `q` is cellular (and, exchanging `p` and `q`, so is its fibre over `p`).

## References

* M. Brown, *A proof of the generalized Schoenflies theorem*, Bull. Amer. Math. Soc. 66 (1960),
  74–76, Theorems 0, 3 and 4.
-/

public section

open Function Metric Module Set Filter Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section OneInverseSet

variable [NormedSpace ℝ F] {f : E → sphere (0 : F) 1} {y : sphere (0 : F) 1}

omit [NormedSpace ℝ F] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Two points of the closed ball with the same image under `f`, not in the fibre over `y`, are
equal, when `f` is injective off that fibre. -/
private theorem eq_of_apply_eq (hinj : InjOn f (closedBall 0 1 \ f ⁻¹' {y})) {x x' : E}
    (hx : x ∈ closedBall 0 1) (hx' : x' ∈ closedBall 0 1) (h : f x = f x') (hy : f x ≠ y) :
    x = x' :=
  hinj ⟨hx, hy⟩ ⟨hx', fun h' ↦ hy (h.trans h')⟩ h

omit [NormedSpace ℝ F] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- When `f` is injective off the fibre over `y`, and that fibre misses the unit sphere, `f` is
injective on the unit sphere. -/
private theorem injective_sphere (hinj : InjOn f (closedBall 0 1 \ f ⁻¹' {y}))
    (hy : y ∉ f '' sphere 0 1) : Injective fun x : sphere (0 : E) 1 ↦ f x :=
  fun x x' h ↦ Subtype.ext <| eq_of_apply_eq hinj (sphere_subset_closedBall x.property)
    (sphere_subset_closedBall x'.property) h fun h ↦ hy ⟨x, x.property, h⟩

omit [FiniteDimensional ℝ E] in
/-- **The image of the closed ball is not the whole sphere.** By the Jordan–Brouwer separation
theorem the embedded sphere `f(∂Q)` separates `Sⁿ`, while `f` maps the open ball onto a connected
set disjoint from `f(∂Q)`. -/
private theorem exists_notMem_image_closedBall (hEF : finrank ℝ F = finrank ℝ E + 1)
    (hf : ContinuousOn f (closedBall 0 1)) (hinj : InjOn f (closedBall 0 1 \ f ⁻¹' {y}))
    (hy : y ∉ f '' sphere 0 1) : ∃ p, p ∉ f '' closedBall 0 1 := by
  by_contra! h
  have hne {x : E} (hx : x ∈ sphere (0 : E) 1) : f x ≠ y := fun h ↦ hy ⟨x, hx, h⟩
  have hc : Continuous fun x : sphere (0 : E) 1 ↦ f x :=
    hf.comp_continuous continuous_subtypeVal fun x ↦ sphere_subset_closedBall x.property
  have hi := injective_sphere hinj hy
  -- The complement of `f(∂Q)` is the image of the open ball, which is connected.
  have hrange : (range fun x : sphere (0 : E) 1 ↦ f x)ᶜ = f '' ball 0 1 := by
    ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := h z
      refine ⟨x, ?_, rfl⟩
      rw [← closedBall_sdiff_sphere]
      exact ⟨hx, fun hxs ↦ hz ⟨⟨x, hxs⟩, rfl⟩⟩
    · rintro ⟨x, hx, rfl⟩ ⟨s, hs⟩
      exact sphere_disjoint_ball.ne_of_mem s.property hx <| eq_of_apply_eq hinj
        (sphere_subset_closedBall s.property) (ball_subset_closedBall hx) hs (hne s.property)
  exact not_isPreconnected_compl_range_sphere hEF hc hi
    (hrange ▸ isPreconnected_ball.image f (hf.mono ball_subset_closedBall))

omit [FiniteDimensional ℝ E] in
/-- **Brown's theorem on inverse sets.** Let `E` be a real normed space of dimension `n`, and let
`f` map the closed unit ball `Q` of `E` continuously into the unit sphere `Sⁿ` of a real normed
space of dimension `n + 1`. Suppose that the fibre `Q ∩ f⁻¹(y)` of a point `y` of `f(Q)` lies in
the open ball and that `f` is injective off it, so that it is the only inverse set of `f`. Then
this fibre is cellular. The space `E` need not be assumed finite-dimensional: `f` is injective on
its unit sphere, which is infinite when `E` is infinite-dimensional, while `n` is then `0` and the
unit sphere of the target is finite. -/
theorem isCellularSet_closedBall_inter_preimage (hEF : finrank ℝ F = finrank ℝ E + 1)
    (hf : ContinuousOn f (closedBall 0 1)) (hinj : InjOn f (closedBall 0 1 \ f ⁻¹' {y}))
    (hy : y ∉ f '' sphere 0 1) (hy' : y ∈ f '' closedBall 0 1) :
    IsCellularSet E (closedBall (0 : E) 1 ∩ f ⁻¹' {y}) := by
  have := finiteDimensional_of_injective_sphere hEF (injective_sphere hinj hy)
  have : FiniteDimensional ℝ F := .of_finrank_pos (by omega)
  set n := finrank ℝ E
  obtain ⟨p, hp⟩ := exists_notMem_image_closedBall hEF hf hinj hy
  have hQp {x : E} (hx : x ∈ closedBall 0 1) : f x ≠ p := fun h ↦ hp ⟨x, hx, h⟩
  have hyp : y ≠ p := by
    obtain ⟨x, hx, rfl⟩ := hy'
    exact hQp hx
  -- Read `Sⁿ \ {p}` in a stereographic chart `φ` of the Euclidean sphere.
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  set e := sphereHomeomorphOfFinrankEq (E := F) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (by simp [hEF, n])
  set φ := stereographic' n (e p)
  have hsrc {z : sphere (0 : F) 1} (hz : z ≠ p) : e z ∈ φ.source := by
    rw [stereographic'_source]
    exact e.injective.ne hz
  set f' : E → EuclideanSpace ℝ (Fin n) := fun x ↦ φ (e (f x))
  have hf'y {x : E} (hx : x ∈ closedBall 0 1) : f' x = φ (e y) ↔ f x = y :=
    ⟨fun h ↦ e.injective (φ.injOn (hsrc (hQp hx)) (hsrc hyp) h), fun h ↦ by simp only [f', h]⟩
  have hfib : closedBall 0 1 ∩ f' ⁻¹' {φ (e y)} = closedBall 0 1 ∩ f ⁻¹' {y} := by
    ext x
    exact and_congr_right fun hx ↦ hf'y hx
  rw [← hfib]
  refine isCellularSet_closedBall_inter_preimage_of_finrank_eq (by simp [n])
    (φ.continuousOn.comp (e.continuous.comp_continuousOn hf) fun x hx ↦ hsrc (hQp hx))
    (fun x hx x' hx' h ↦ hinj ⟨hx.1, fun h' ↦ hx.2 ((hf'y hx.1).2 h')⟩
      ⟨hx'.1, fun h' ↦ hx'.2 ((hf'y hx'.1).2 h')⟩
      (e.injective (φ.injOn (hsrc (hQp hx.1)) (hsrc (hQp hx'.1)) h))) ?_ ?_
  · rw [hfib]
    intro x hx
    rw [← closedBall_sdiff_sphere]
    exact ⟨hx.1, fun h ↦ hy ⟨x, h, hx.2⟩⟩
  · obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨x, hx, rfl⟩

end OneInverseSet

section TwoInverseSets

/-! The lemmas of this section are private and each takes the inner product on `F` itself: a
`variable` line would need the inner product space import to be public. -/

/-- **Trading one inverse set for a point.** Let `g` be a continuous surjection of the unit sphere
onto itself, injective off the fibres `A = g⁻¹(p)` and `B = g⁻¹(q)` over two points `p ≠ q`. Let
`Q` be a compact set containing `B` and missing a point `w` with `g w ∉ {p, q}`. Then there is a
map `φ` of the sphere, continuous on `Q`, whose fibre over some point `w'` within `Q` is exactly `B`
and which is injective on `Q \ B`. It is `g⁻¹ ∘ k ∘ g` for a map `k`, continuous and injective off
`g w`, which is the identity near `p` and pushes `g(Q)` off `q`; near `A` it is the identity. -/
private theorem exists_continuousOn_injOn_preimage_singleton [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {g : sphere (0 : F) 1 → sphere (0 : F) 1} {p q : sphere (0 : F) 1}
    (hg : Continuous g) (hgs : Surjective g) (hpq : p ≠ q) (hinj : InjOn g (g ⁻¹' {p, q})ᶜ)
    {Q : Set (sphere (0 : F) 1)} (hQ : IsCompact Q) (hBQ : g ⁻¹' {q} ⊆ Q)
    {w : sphere (0 : F) 1} (hw : g w ∉ ({p, q} : Set (sphere (0 : F) 1))) (hwQ : w ∉ Q) :
    ∃ φ : sphere (0 : F) 1 → sphere (0 : F) 1, ∃ w', ContinuousOn φ Q ∧
      InjOn φ (Q \ g ⁻¹' {q}) ∧ ∀ x ∈ Q, φ x = w' ↔ g x = q := by
  have : Nonempty (sphere (0 : F) 1) := ⟨p⟩
  set P := (g ⁻¹' {p, q})ᶜ
  have hP {x : sphere (0 : F) 1} : x ∈ P ↔ g x ∉ ({p, q} : Set (sphere (0 : F) 1)) := Iff.rfl
  have hps : p ≠ g w := fun h ↦ hw (h ▸ .inl rfl)
  have hqs : q ≠ g w := fun h ↦ hw (h ▸ .inr rfl)
  -- `g(Q)` misses `g w`, since `g` is injective at `w`.
  have hgQ {x : sphere (0 : F) 1} (hx : x ∈ Q) : g x ≠ g w := fun h ↦
    hwQ (hinj (hP.2 (h ▸ hw)) (hP.2 hw) h ▸ hx)
  obtain ⟨k, hkc, hki, hkid, hkN⟩ := exists_continuousOn_injOn_mapsTo_sphere hps
    (hQ.image hg) (fun ⟨x, hx, h⟩ ↦ hgQ hx h) (isOpen_compl_singleton.mem_nhds hpq)
  have hkp : k p = p := hkid.eq_of_nhds
  -- Off `A`, `k ∘ g` avoids `p` and `q` on `Q`.
  have hkpq {x : sphere (0 : F) 1} (hx : x ∈ Q) (hxp : g x ≠ p) :
      k (g x) ∉ ({p, q} : Set (sphere (0 : F) 1)) := by
    rintro (h | h)
    · exact hxp (hki (hgQ hx) hps (h.trans hkp.symm))
    · exact hkN (mem_image_of_mem g hx) h
  -- Off the two fibres, `g` is inverted by `invFunOn g P`, continuously since the sphere is
  -- compact.
  have hgP : g '' P = ({p, q} : Set (sphere (0 : F) 1))ᶜ := hgs.image_preimage ({p, q}ᶜ)
  have hinv : ContinuousOn (invFunOn g P) (g '' P) :=
    hg.continuousOn.continuousOn_invFunOn_image_of_isCompact isCompact_univ (subset_univ P)
      hinj (by rw [hgP, disjoint_image_left]; exact disjoint_sdiff_left)
  -- The map `φ`: the identity on `A` and `g⁻¹ ∘ k ∘ g` elsewhere. It is injective off `B`, since
  -- `g` is injective off `A ∪ B`.
  have hgQ' : g '' Q ⊆ {g w}ᶜ := fun _ ⟨x, hx, hxz⟩ ↦ hxz ▸ hgQ hx
  obtain ⟨φ, hφc, hgφ, -, hφP, hφi⟩ := hg.continuousOn.exists_continuousOn_injOn_lift hinv
    hinj (fun x _ _ hx ↦ (hgP ▸ hx :)) (hkc.mono hgQ') (hkid.filter_mono nhdsWithin_le_nhds)
    fun x hx hxp ↦ hgP ▸ hkpq hx hxp
  -- `φ` sends exactly the points of `B` in `Q` to `φ b`, for any `b ∈ B`.
  obtain ⟨b, hb⟩ := hgs q
  have hbQ : b ∈ Q := hBQ hb
  have hbp : g b ≠ p := hb ▸ hpq.symm
  refine ⟨φ, φ b, hφc, hφi (Q \ g ⁻¹' {q}) sdiff_subset
    (hki.mono ((image_mono sdiff_subset).trans hgQ')) (hinj.mono fun x ⟨⟨_, hxq⟩, hxp⟩ ↦ by
      simp only [P, mem_compl_iff, mem_preimage, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hxp, hxq⟩),
    fun x hx ↦ ⟨fun h ↦ hki (hgQ hx) hqs (by rw [← hgφ x hx, h, hgφ b hbQ, hb]),
      fun h ↦ hinj (hφP x hx (h ▸ hpq.symm)) (hφP b hbQ hbp)
        (by rw [hgφ x hx, hgφ b hbQ, h, hb])⟩⟩

omit [FiniteDimensional ℝ E] in
/-- The fibre over `q` is cellular when `n ≥ 1`, `p ≠ q` and the ambient space has an inner
product. -/
private theorem isCellularSet_preimage_singleton_of_injOn_of_ne [InnerProductSpace ℝ F]
    {g : sphere (0 : F) 1 → sphere (0 : F) 1} {p q : sphere (0 : F) 1} (hn : 1 ≤ finrank ℝ E)
    (hEF : finrank ℝ F = finrank ℝ E + 1) (hg : Continuous g) (hgs : Surjective g) (hpq : p ≠ q)
    (hinj : InjOn g (g ⁻¹' {p, q})ᶜ) : IsCellularSet E (g ⁻¹' {q}) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos hn
  have : FiniteDimensional ℝ F := .of_finrank_pos (by omega)
  set B := g ⁻¹' {q}
  have hBc : IsCompact B := (isClosed_singleton.preimage hg).isCompact
  -- A point `w` whose image is neither `p` nor `q`: the sphere is infinite.
  obtain ⟨z, hz⟩ : ∃ z : sphere (0 : F) 1, z ∉ ({p, q} : Set (sphere (0 : F) 1)) := by
    have hF : 1 < Module.rank ℝ F := by
      rw [← finrank_eq_rank]
      exact_mod_cast (by omega : 1 < finrank ℝ F)
    have := (Metric.infinite_sphere hF (0 : F) one_pos).to_subtype
    exact (Set.toFinite _).infinite_compl.nonempty
  obtain ⟨w, rfl⟩ := hgs z
  -- The cell `Q`: a large closed ball in the stereographic chart from `w`, read on `E`. It
  -- contains `B` in its interior, and `w` is not in it.
  obtain ⟨ψ, hψc, hψi, hψw, hBψ⟩ := exists_continuous_injective_subset_image_ball hEF hBc
    fun h ↦ hz (.inr h)
  set Q := ψ '' closedBall 0 1
  have hψQ : MapsTo ψ (closedBall 0 1) Q := mapsTo_image ψ _
  obtain ⟨φ, w', hφc, hφi, hφw⟩ := exists_continuousOn_injOn_preimage_singleton hg hgs hpq hinj
    ((isCompact_closedBall 0 1).image hψc) (hBψ.trans (image_mono ball_subset_closedBall)) hz
    fun ⟨v, _, hv⟩ ↦ hψw v hv
  have hfib {v : E} (hv : v ∈ closedBall 0 1) : φ (ψ v) = w' ↔ ψ v ∈ B := hφw _ (hψQ hv)
  -- `φ ∘ ψ` maps the closed ball into the sphere with the only inverse set `ψ⁻¹(B)`.
  have hX := isCellularSet_closedBall_inter_preimage (f := fun v ↦ φ (ψ v)) (y := w') hEF
    (hφc.comp hψc.continuousOn hψQ)
    (fun v hv v' hv' h ↦ hψi (hφi ⟨hψQ hv.1, fun h' ↦ hv.2 ((hfib hv.1).2 h')⟩
      ⟨hψQ hv'.1, fun h' ↦ hv'.2 ((hfib hv'.1).2 h')⟩ h))
    (fun ⟨v, hv, hvw⟩ ↦ by
      obtain ⟨u, hu, huv⟩ := hBψ ((hfib (sphere_subset_closedBall hv)).1 hvw)
      rw [hψi huv] at hu
      exact (mem_ball_zero_iff.1 hu).ne (mem_sphere_zero_iff_norm.1 hv))
    (by
      obtain ⟨b, hb⟩ := hgs q
      obtain ⟨v, hv, rfl⟩ := hBψ hb
      exact ⟨v, ball_subset_closedBall hv, (hfib (ball_subset_closedBall hv)).2 hb⟩)
  have himg : ψ '' (closedBall 0 1 ∩ (fun v ↦ φ (ψ v)) ⁻¹' {w'}) = B := by
    refine Subset.antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact (hfib hv.1).1 hv.2
    · obtain ⟨v, hv, rfl⟩ := hBψ hx
      exact ⟨v, ⟨ball_subset_closedBall hv, (hfib (ball_subset_closedBall hv)).2 hx⟩, rfl⟩
  exact himg ▸ hX.image isOpen_univ (subset_univ _) hψc.continuousOn hψi.injOn

end TwoInverseSets

section TwoInverseSetsNormed

variable [NormedSpace ℝ F] {g : sphere (0 : F) 1 → sphere (0 : F) 1} {p q : sphere (0 : F) 1}

/-- In dimension zero the sphere is a pair of points, so a surjection of it onto itself is
injective, and its fibres are single points, which are cellular. -/
private theorem isCellularSet_preimage_singleton_of_finrank_eq_zero
    (hn : finrank ℝ E = 0) (hEF : finrank ℝ F = finrank ℝ E + 1) (hgs : Surjective g) :
    IsCellularSet E (g ⁻¹' {q}) := by
  have := finite_sphere_of_finrank_eq_one (hEF.trans (by rw [hn])) (0 : F) 1
  have : Subsingleton E := finrank_zero_iff.1 hn
  obtain ⟨b, rfl⟩ := hgs q
  have hb : g ⁻¹' {g b} = (fun _ : E ↦ b) '' closedBall 0 1 := by
    rw [(nonempty_closedBall.2 zero_le_one).image_const, ← image_singleton,
      (Finite.injective_iff_surjective.2 hgs).preimage_image]
  exact hb ▸ (isCellularSet_closedBall 0 zero_le_one).image isOpen_univ (subset_univ _)
    continuousOn_const (injOn_of_subsingleton _ _)

/-- **Brown's theorem on two inverse sets.** Let `E` be a finite-dimensional real normed space
of dimension `n`, and let `g` be a continuous surjection of the unit sphere `Sⁿ` of a real normed
space of dimension `n + 1` onto itself. Suppose that `g` is injective off the fibres over two
points `p` and `q`, so that these are its only inverse sets. Then the fibre over `q` is cellular;
exchanging `p` and `q`, so is the fibre over `p`. The points may be equal, when `g` has at most one
inverse set. For `n = 0` the sphere is a pair of points, and the fibre is a single point. -/
theorem isCellularSet_preimage_singleton_of_injOn (hEF : finrank ℝ F = finrank ℝ E + 1)
    (hg : Continuous g) (hgs : Surjective g) (hinj : InjOn g (g ⁻¹' {p, q})ᶜ) :
    IsCellularSet E (g ⁻¹' {q}) := by
  have : FiniteDimensional ℝ F := .of_finrank_pos (by omega)
  obtain hn | hn := Nat.eq_zero_or_pos (finrank ℝ E)
  · exact isCellularSet_preimage_singleton_of_finrank_eq_zero hn hEF hgs
  -- If `p = q`, replace `p` by the antipode of `q`.
  obtain ⟨p, hpq, hinj⟩ : ∃ p, p ≠ q ∧ InjOn g (g ⁻¹' {p, q})ᶜ := by
    obtain rfl | hpq := eq_or_ne p q
    · exact ⟨-p, (ne_neg_of_mem_unit_sphere ℝ p).symm,
        hinj.mono <| compl_subset_compl.2 <| preimage_mono <| by simp⟩
    · exact ⟨p, hpq, hinj⟩
  -- Conjugate `g` by a homeomorphism onto the unit sphere of a Euclidean space.
  let e := sphereHomeomorphOfFinrankEq (E := F) (F := EuclideanSpace ℝ (Fin (finrank ℝ F)))
    (by simp)
  have h := isCellularSet_preimage_singleton_of_injOn_of_ne (E := E) (g := e ∘ g ∘ e.symm)
    (p := e p) (q := e q) hn (by simp [hEF]) (by fun_prop)
    (e.surjective.comp (hgs.comp e.symm.surjective)) (e.injective.ne hpq) <|
    e.injective.comp_injOn <| hinj.comp e.symm.injective.injOn fun x hx ↦ by simpa using hx
  have hq : e.symm '' (e ∘ g ∘ e.symm ⁻¹' {e q}) = g ⁻¹' {q} := by
    ext x
    simp [e.symm.image_eq_preimage_symm]
  exact hq ▸ h.image isOpen_univ (subset_univ _) e.symm.continuous.continuousOn
    e.symm.injective.injOn

end TwoInverseSetsNormed

end TauCeti
