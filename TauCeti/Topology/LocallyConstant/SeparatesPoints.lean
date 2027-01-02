/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.Group.AddChar.Basic

/-!
# Exact interpolation by a point-separating algebra of locally constant functions

Let `A` be a subalgebra of the locally constant functions `X → k`, with values in a field `k`, that
separates the points of `X`. Then on every compact set `S`, `A` interpolates the indicator of every
clopen set exactly: some `f ∈ A` equals `1` on `S ∩ C` and `0` on `S \ C`
(`LocallyConstant.exists_mem_subalgebra_eqOn_indicator_of_separatesPoints`). This is the locally
constant analogue of the Stone–Weierstrass theorem, with equality in place of uniform
approximation; no topology on `k` and no separation axiom on `X` are used. For a finite discrete
`X` it recovers the algebraic statement `Subalgebra.eq_top_of_separatesPoints` that a
point-separating subalgebra of `X → k` is everything.

The proof normalizes a separating function `g` with `g p ≠ g q` to `h = (g - g q) / (g p - g q)`,
which is `1` at `p` and vanishes on the open set where it takes the value `0`, a neighbourhood
of `q`. Finitely many of these cover a compact set `T` avoiding `p`, and their product is `1` at
`p` and `0` on `T`. For disjoint compact sets `P` and `T`, finitely many such functions `f_p`,
each equal to `1` near a point `p` of `P`, give `1 - ∏ (1 - f_p)`, which is `1` on `P` and `0`
on `T` (`LocallyConstant.exists_mem_subalgebra_eqOn_one_eqOn_zero_of_separatesPoints`).

A space whose points are separated by locally constant functions, with values in any type, is
totally separated, hence Hausdorff (`LocallyConstant.totallySeparatedSpace_of_separatesPoints`).

Locally constant additive characters with trivial common kernel generate such an algebra
(`AddChar.separatesPoints_adjoin_range_of_separates`), for instance the characters `u ↦ ψ (B u y)`
of a separating pairing; this is how the irreducibility of the Schrödinger model on locally
constant compactly supported functions reduces to translations and modulations.
-/

public section

open Set Filter Topology

namespace LocallyConstant

variable {X k : Type*} [TopologicalSpace X]

/-- A space whose points are separated by locally constant functions is totally separated: the
fibre of a separating function through one point is a clopen set missing the other. -/
theorem totallySeparatedSpace_of_separatesPoints {Y : Type*} {S : Set (LocallyConstant X Y)}
    (hS : ((⇑) '' S).SeparatesPoints) : TotallySeparatedSpace X :=
  totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy ↦ by
    obtain ⟨_, ⟨f, -, rfl⟩, hf⟩ := hS hxy
    exact ⟨{z | f z = f x}, f.isLocallyConstant.isClopen_fiber _, rfl, fun h ↦ hf h.symm⟩

variable [Field k] {A : Subalgebra k (LocallyConstant X k)}

/-- A point-separating algebra of locally constant functions contains, for a point `p` outside a
compact set `T`, a function equal to `1` at `p` and to `0` on `T`. -/
theorem exists_mem_subalgebra_eq_one_eqOn_zero_of_separatesPoints
    (hA : ((⇑) '' (A : Set (LocallyConstant X k))).SeparatesPoints) {p : X} {T : Set X}
    (hT : IsCompact T) (hpT : p ∉ T) : ∃ f ∈ A, f p = 1 ∧ EqOn f 0 T := by
  classical
  -- For each `q ∈ T`, a normalized separating function, `1` at `p` and `0` near `q`.
  have hloc (q : X) (hq : q ∈ T) :
      ∃ h ∈ A, h p = 1 ∧ {x | h x = 0} ∈ 𝓝 q := by
    obtain ⟨_, ⟨g, hg, rfl⟩, hgpq⟩ := hA (ne_of_mem_of_not_mem hq hpT).symm
    let h := (g p - g q)⁻¹ • (g - algebraMap k _ (g q))
    refine ⟨h, A.smul_mem (A.sub_mem hg (A.algebraMap_mem _)) _, ?_, ?_⟩
    · simp [h, sub_apply, sub_ne_zero.2 hgpq]
    · exact (h.isLocallyConstant.isOpen_fiber 0).mem_nhds (by simp [h, sub_apply])
  choose! h hA' hp hq using hloc
  obtain ⟨t, htT, hTt⟩ := hT.elim_nhds_subcover (fun q ↦ {x | h q x = 0}) hq
  refine ⟨∏ q ∈ t, h q, A.prod_mem fun q hq' ↦ hA' q (htT q hq'), ?_, fun x hx ↦ ?_⟩
  · rw [prod_apply]
    exact Finset.prod_eq_one fun q hq' ↦ hp q (htT q hq')
  · obtain ⟨q, hq', hxq⟩ := mem_iUnion₂.1 (hTt hx)
    rw [prod_apply, Pi.zero_apply]
    exact Finset.prod_eq_zero hq' hxq

/-- A point-separating algebra of locally constant functions contains, for two disjoint compact
sets `P` and `T`, a function equal to `1` on `P` and to `0` on `T`. -/
theorem exists_mem_subalgebra_eqOn_one_eqOn_zero_of_separatesPoints
    (hA : ((⇑) '' (A : Set (LocallyConstant X k))).SeparatesPoints) {P T : Set X}
    (hP : IsCompact P) (hT : IsCompact T) (hPT : Disjoint P T) :
    ∃ f ∈ A, EqOn f 1 P ∧ EqOn f 0 T := by
  classical
  have hloc (p : X) (hp : p ∈ P) : ∃ f ∈ A, {x | f x = 1} ∈ 𝓝 p ∧ EqOn f 0 T := by
    obtain ⟨f, hf, hfp, hfT⟩ :=
      exists_mem_subalgebra_eq_one_eqOn_zero_of_separatesPoints hA hT (hPT.notMem_of_mem_left hp)
    exact ⟨f, hf, (f.isLocallyConstant.isOpen_fiber 1).mem_nhds hfp, hfT⟩
  choose! f hfA hfp hfT using hloc
  obtain ⟨t, htP, hPt⟩ := hP.elim_nhds_subcover (fun p ↦ {x | f p x = 1}) hfp
  have hmem : ∏ p ∈ t, (1 - f p) ∈ A :=
    A.prod_mem fun p _ ↦ A.sub_mem A.one_mem (hfA p (htP p ‹_›))
  refine ⟨1 - ∏ p ∈ t, (1 - f p), A.sub_mem A.one_mem hmem, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hPt hx)
    have hzero : ∏ p ∈ t, (1 - f p x) = 0 :=
      Finset.prod_eq_zero hp (sub_eq_zero.2 (Eq.symm hxp))
    simp [sub_apply, hzero]
  · have hone : ∏ p ∈ t, (1 - f p x) = 1 :=
      Finset.prod_eq_one fun p hp ↦ by simp [hfT p (htP p hp) hx]
    simp [sub_apply, hone]

/-- **Exact interpolation of indicators.** A point-separating algebra of locally constant
functions agrees on any compact set `S` with the indicator of any clopen set `C`. -/
theorem exists_mem_subalgebra_eqOn_indicator_of_separatesPoints
    (hA : ((⇑) '' (A : Set (LocallyConstant X k))).SeparatesPoints) {S C : Set X}
    (hS : IsCompact S) (hC : IsClopen C) : ∃ f ∈ A, EqOn f (C.indicator 1) S := by
  obtain ⟨f, hf, h1, h0⟩ := exists_mem_subalgebra_eqOn_one_eqOn_zero_of_separatesPoints hA
    (hS.inter_right hC.isClosed) (hS.diff hC.isOpen) (disjoint_sdiff_right.mono_left
      inter_subset_right)
  refine ⟨f, hf, fun x hx ↦ ?_⟩
  by_cases hxC : x ∈ C
  · simpa [hxC] using h1 ⟨hx, hxC⟩
  · simpa [hxC] using h0 ⟨hx, hxC⟩

end LocallyConstant

/-- Locally constant functions `f i` that are additive characters `χ i` with trivial common kernel
generate a point-separating algebra. -/
theorem AddChar.separatesPoints_adjoin_range_of_separates {I G k : Type*} [AddGroup G]
    [TopologicalSpace G] [CommSemiring k] {f : I → LocallyConstant G k} {χ : I → AddChar G k}
    (hf : ∀ i x, f i x = χ i x) (hsep : ∀ x, (∀ i, χ i x = 1) → x = 0) :
    ((⇑) '' (Algebra.adjoin k (range f) : Set (LocallyConstant G k))).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := exists_ne_of_separates hsep hxy
  exact ⟨f i, ⟨f i, Algebra.subset_adjoin (mem_range_self i), rfl⟩, by rwa [hf, hf]⟩
