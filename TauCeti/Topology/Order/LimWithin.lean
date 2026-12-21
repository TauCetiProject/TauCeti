/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
import TauCeti.Topology.Closure

/-!
# Left and right limits along a set

For a function `f` on a linear order `X` and a set `s` of points of `X`,
`Function.leftLimWithin f s` sends `a` to the limit of `f x` as `x ∈ s` tends to `a` with `x < a`,
and `Function.rightLimWithin f s` sends `a` to the limit as `x ∈ s` tends to `a` with `a < x`. As
for Mathlib's `Function.leftLim` and `Function.rightLim`, which are the case `s = univ`, the value
at `a` is `f a` when `a` is not an accumulation point of `s` from that side, or when the limit does
not exist.

These functions regularize a path which is only known to behave well along a countable dense set `s`
of times. If `f` has one-sided limits along `s` at every point, and `s` is dense and contains the
points isolated on the right, then `Function.rightLimWithin f s` is càdlàg. This is how the càdlàg
modification of a martingale is constructed. The order need not be densely ordered: points isolated
on one side are allowed, and at a point isolated on the right the right limit is the value of `f`.

## Main definitions

* `Function.leftLimWithin f s`, `Function.rightLimWithin f s`: the one-sided limits of `f` along
  `s`.

## Main results

* `tendsto_leftLimWithin_of_tendsto`, `leftLimWithin_eq_of_tendsto`, `leftLimWithin_eq_of_eq_bot`
  and `leftLimWithin_eq_of_not_tendsto`: the characterization of `leftLimWithin`.
* `Filter.Tendsto.leftLimWithin_nhdsLT_of_dense`, `Filter.Tendsto.rightLimWithin_nhdsLT_of_dense`:
  if `f` tends to `y` on the left of `a` along a dense set `s`, then so do both regularized
  functions, along all the points on the left of `a`.
* `continuousWithinAt_rightLimWithin_Ici_of_dense`: right continuity of `rightLimWithin f s`.
* `isCadlag_rightLimWithin_of_dense`: `rightLimWithin f s` is càdlàg.

Every statement has a mirror image, with left and right exchanged.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Auxiliary/LeftLimWithin.lean` by Rémy Degenne, declarations `leftLimWithin`,
`rightLimWithin` and the lemmas on them for a general codomain. That file follows Mathlib's
`Mathlib/Topology/Order/LeftRightLim.lean`, by Sébastien Gouëzel.
-/

public section

open Filter Function Set
open scoped Topology

variable {X Y : Type*} [LinearOrder X] [TopologicalSpace Y] {f : X → Y} {s : Set X} {a : X} {y : Y}

/-- The limit of `f` strictly to the left of `a` along the set `s`, for the order topology on `X`.
If `a` is not an accumulation point of `s` from the left, or if `f` has no limit there, this is
`f a`. For `s = univ` it is `Function.leftLim f a`. -/
@[to_dual /-- The limit of `f` strictly to the right of `a` along the set `s`, for the order
topology on `X`. If `a` is not an accumulation point of `s` from the right, or if `f` has no limit
there, this is `f a`. For `s = univ` it is `Function.rightLim f a`. -/]
noncomputable def Function.leftLimWithin (f : X → Y) (s : Set X) (a : X) : Y := by
  classical
  haveI : Nonempty Y := ⟨f a⟩
  letI : TopologicalSpace X := Preorder.topology X
  exact if 𝓝[s ∩ Iio a] a = ⊥ ∨ ¬∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y) then f a else
    limUnder (𝓝[s ∩ Iio a] a) f

@[to_dual (attr := simp)]
theorem leftLimWithin_univ (f : X → Y) : leftLimWithin f univ = leftLim f := by
  ext a
  rw [leftLimWithin, leftLim, univ_inter]

section Characterization

variable [TopologicalSpace X] [OrderTopology X]

@[to_dual]
theorem leftLimWithin_eq_of_tendsto [T2Space Y] [h : (𝓝[s ∩ Iio a] a).NeBot]
    (h' : Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) : leftLimWithin f s a = y := by
  have h'' : ∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y) := ⟨y, h'⟩
  rw [‹OrderTopology X›.topology_eq_generate_intervals] at h h' h''
  simp only [leftLimWithin, neBot_iff.mp h, h'', not_true, or_self_iff, ite_false]
  exact lim_eq h'

@[to_dual rightLimWithin_eq_of_eq_bot]
theorem leftLimWithin_eq_of_eq_bot (f : X → Y) (h : 𝓝[s ∩ Iio a] a = ⊥) :
    leftLimWithin f s a = f a := by
  rw [‹OrderTopology X›.topology_eq_generate_intervals] at h
  simp [leftLimWithin, h]

/-- At a point isolated on the left, the left limit along any set is the value of the function. -/
@[to_dual rightLimWithin_eq_of_nhdsGT_eq_bot
/-- At a point isolated on the right, the right limit along any set is the value of the
function. -/]
theorem leftLimWithin_eq_of_nhdsLT_eq_bot (f : X → Y) (s : Set X) (h : 𝓝[<] a = ⊥) :
    leftLimWithin f s a = f a :=
  leftLimWithin_eq_of_eq_bot f (eq_bot_mono (nhdsWithin_mono _ inter_subset_right) h)

@[to_dual]
theorem leftLimWithin_eq_of_not_tendsto (f : X → Y)
    (h : ¬∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) : leftLimWithin f s a = f a := by
  rw [‹OrderTopology X›.topology_eq_generate_intervals] at h
  simp [leftLimWithin, h]

@[to_dual]
theorem tendsto_leftLimWithin_of_tendsto (h : ∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) :
    Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 (leftLimWithin f s a)) := by
  rcases eq_or_neBot (𝓝[s ∩ Iio a] a) with h' | h'
  · simp [h']
  rw [‹OrderTopology X›.topology_eq_generate_intervals] at h h' ⊢
  simp only [leftLimWithin, neBot_iff.1 h', h, not_true_eq_false, or_self, ↓reduceIte]
  exact tendsto_nhds_limUnder h

@[to_dual]
theorem ContinuousWithinAt.leftLimWithin_eq [T2Space Y]
    (hf : ContinuousWithinAt f (s ∩ Iio a) a) : leftLimWithin f s a = f a := by
  rcases eq_or_neBot (𝓝[s ∩ Iio a] a) with h | h
  · exact leftLimWithin_eq_of_eq_bot f h
  · exact leftLimWithin_eq_of_tendsto hf.tendsto

@[to_dual]
theorem IsLeftContinuous.leftLimWithin_eq [T2Space Y] (hf : IsLeftContinuous f) (s : Set X) :
    leftLimWithin f s = f :=
  funext fun a ↦ ((hf a).mono inter_subset_right).leftLimWithin_eq

end Characterization

@[to_dual]
theorem leftLimWithin_eq_of_isBot (ha : IsBot a) : leftLimWithin f s a = f a := by
  let : TopologicalSpace X := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  apply leftLimWithin_eq_of_nhdsLT_eq_bot
  simp [ha.isMin.Iio_eq]

section Regularization

variable [TopologicalSpace X] [OrderTopology X]

/-- A point which is not isolated on the left is an accumulation point from the left of every dense
set. -/
@[to_dual /-- A point which is not isolated on the right is an accumulation point from the right of
every dense set. -/]
theorem Dense.nhdsWithin_inter_Iio_neBot (hs : Dense s) [(𝓝[<] a).NeBot] :
    (𝓝[s ∩ Iio a] a).NeBot := by
  rw [inter_comm, nhdsWithin_inter', ← frequently_mem_iff_neBot]
  exact hs.frequently_mem_nhdsWithin isOpen_Iio

/-- If `f` maps the points of `s` in the interval `(u, v)` into a closed set `V`, then so does
`leftLimWithin f s`, at each point `c` of the interval at which it is a limit of values of `f`. -/
@[to_dual /-- If `f` maps the points of `s` in the interval `(v, u)` into a closed set `V`, then so
does `rightLimWithin f s`, at each point `c` of the interval at which it is a limit of values of
`f`. -/]
private theorem leftLimWithin_mem {V : Set Y} (hV : IsClosed V) {u v c : X} (huc : u < c)
    (hcv : c < v) (hf : ∀ x ∈ s, u < x → x < v → f x ∈ V)
    (hc : c ∉ s → (𝓝[s ∩ Iio c] c).NeBot ∧ ∃ y, Tendsto f (𝓝[s ∩ Iio c] c) (𝓝 y)) :
    leftLimWithin f s c ∈ V := by
  by_cases h : (𝓝[s ∩ Iio c] c).NeBot ∧ ∃ y, Tendsto f (𝓝[s ∩ Iio c] c) (𝓝 y)
  · have := h.1
    refine hV.mem_of_tendsto (tendsto_leftLimWithin_of_tendsto h.2) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds huc)]
      with x hx hux
    exact hf x hx.1 hux (lt_trans hx.2 hcv)
  · have hcs : c ∈ s := by_contra fun hcs ↦ h (hc hcs)
    have heq : leftLimWithin f s c = f c := by
      rcases not_and_or.1 h with h | h
      · exact leftLimWithin_eq_of_eq_bot f (not_neBot.1 h)
      · exact leftLimWithin_eq_of_not_tendsto f h
    exact heq ▸ hf c hcs huc hcv

/-- The common step of the regularization theorems. The function `g` is one of the two regularized
functions of `f`, `P c` ensures that `g c` is a limit of values of `f` on `s`, and `t` is `s` or the
whole space. -/
@[to_dual]
private theorem tendsto_nhdsWithin_Iio_of_forall_isClosed [RegularSpace Y] {g : X → Y}
    {P : X → Prop} {t : Set X}
    (hg : ∀ ⦃V : Set Y⦄, IsClosed V → ∀ ⦃u c⦄, u < c → c < a →
      (∀ x ∈ s, u < x → x < a → f x ∈ V) → P c → g c ∈ V)
    (h : Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) (ht : ∀ᶠ c in 𝓝[t ∩ Iio a] a, P c) :
    Tendsto g (𝓝[t ∩ Iio a] a) (𝓝 y) := by
  refine (closed_nhds_basis y).tendsto_right_iff.2 fun V hV ↦ ?_
  by_cases ha : ∃ b, b < a
  swap
  · have hempty : Iio a = ∅ := eq_empty_iff_forall_notMem.2 fun b hb ↦ ha ⟨b, hb⟩
    simp [hempty]
  obtain ⟨W, hW, hWV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h hV.1)
  obtain ⟨u, hua, huW⟩ := exists_Ioc_subset_of_mem_nhds hW ha
  filter_upwards [ht, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hua)]
    with c hPc hc huc
  exact hg hV.2 huc hc.2 (fun x hxs hux hxa ↦ hWV ⟨huW ⟨hux, hxa.le⟩, hxs, hxa⟩) hPc

/-- If `f` tends to `y` on the left of `a` along `s`, then so does `leftLimWithin f s`. -/
@[to_dual /-- If `f` tends to `y` on the right of `a` along `s`, then so does
`rightLimWithin f s`. -/]
theorem Filter.Tendsto.leftLimWithin_nhdsWithin_Iio [RegularSpace Y]
    (h : Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) :
    Tendsto (leftLimWithin f s) (𝓝[s ∩ Iio a] a) (𝓝 y) :=
  tendsto_nhdsWithin_Iio_of_forall_isClosed (P := (· ∈ s))
    (fun _ hV _ _ huc hca hf hc ↦ leftLimWithin_mem hV huc hca hf (absurd hc)) h
    (eventually_nhdsWithin_of_forall fun _ hc ↦ hc.1)

/-- If `f` tends to `y` on the left of `a` along `s`, then so does `rightLimWithin f s`. -/
@[to_dual /-- If `f` tends to `y` on the right of `a` along `s`, then so does
`leftLimWithin f s`. -/]
theorem Filter.Tendsto.rightLimWithin_nhdsWithin_Iio [RegularSpace Y]
    (h : Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) :
    Tendsto (rightLimWithin f s) (𝓝[s ∩ Iio a] a) (𝓝 y) :=
  tendsto_nhdsWithin_Iio_of_forall_isClosed (P := (· ∈ s))
    (fun _ hV _ _ huc hca hf hc ↦
      rightLimWithin_mem hV hca huc (fun x hx hxa hux ↦ hf x hx hux hxa) (absurd hc)) h
    (eventually_nhdsWithin_of_forall fun _ hc ↦ hc.1)

/-- Let `s` be a dense set which contains the points close to `a` on its left that are isolated on
the left, and suppose that `f` has a left limit along `s` at the points close to `a` on its left. If
`f` tends to `y` on the left of `a` along `s`, then `leftLimWithin f s` tends to `y` on the left of
`a`, along all points and not only those of `s`. -/
@[to_dual /-- Let `s` be a dense set which contains the points close to `a` on its right that are
isolated on the right, and suppose that `f` has a right limit along `s` at the points close to `a`
on its right. If `f` tends to `y` on the right of `a` along `s`, then `rightLimWithin f s` tends to
`y` on the right of `a`, along all points and not only those of `s`. -/]
theorem Filter.Tendsto.leftLimWithin_nhdsLT_of_dense [RegularSpace Y]
    (h : Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) (hs : Dense s)
    (hs' : ∀ᶠ c in 𝓝[<] a, 𝓝[<] c = ⊥ → c ∈ s)
    (hlim : ∀ᶠ c in 𝓝[<] a, ∃ z, Tendsto f (𝓝[s ∩ Iio c] c) (𝓝 z)) :
    Tendsto (leftLimWithin f s) (𝓝[<] a) (𝓝 y) := by
  rw [← univ_inter (Iio a)] at hs' hlim ⊢
  refine tendsto_nhdsWithin_Iio_of_forall_isClosed
    (P := fun c ↦ (𝓝[<] c = ⊥ → c ∈ s) ∧ ∃ z, Tendsto f (𝓝[s ∩ Iio c] c) (𝓝 z))
    (fun _ hV _ c huc hca hf hc ↦ leftLimWithin_mem hV huc hca hf fun hcs ↦ ⟨?_, hc.2⟩) h
    (hs'.and hlim)
  have : (𝓝[<] c).NeBot := ⟨mt hc.1 hcs⟩
  exact hs.nhdsWithin_inter_Iio_neBot

/-- Let `s` be a dense set which contains the points close to `a` on its left that are isolated on
the right, and suppose that `f` has a right limit along `s` at the points close to `a` on its left.
If `f` tends to `y` on the left of `a` along `s`, then `rightLimWithin f s` tends to `y` on the left
of `a`, along all points and not only those of `s`. -/
@[to_dual /-- Let `s` be a dense set which contains the points close to `a` on its right that are
isolated on the left, and suppose that `f` has a left limit along `s` at the points close to `a` on
its right. If `f` tends to `y` on the right of `a` along `s`, then `leftLimWithin f s` tends to `y`
on the right of `a`, along all points and not only those of `s`. -/]
theorem Filter.Tendsto.rightLimWithin_nhdsLT_of_dense [RegularSpace Y]
    (h : Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) (hs : Dense s)
    (hs' : ∀ᶠ c in 𝓝[<] a, 𝓝[>] c = ⊥ → c ∈ s)
    (hlim : ∀ᶠ c in 𝓝[<] a, ∃ z, Tendsto f (𝓝[s ∩ Ioi c] c) (𝓝 z)) :
    Tendsto (rightLimWithin f s) (𝓝[<] a) (𝓝 y) := by
  rw [← univ_inter (Iio a)] at hs' hlim ⊢
  refine tendsto_nhdsWithin_Iio_of_forall_isClosed
    (P := fun c ↦ (𝓝[>] c = ⊥ → c ∈ s) ∧ ∃ z, Tendsto f (𝓝[s ∩ Ioi c] c) (𝓝 z))
    (fun _ hV _ c huc hca hf hc ↦ rightLimWithin_mem hV hca huc
      (fun x hx hxa hux ↦ hf x hx hux hxa) fun hcs ↦ ⟨?_, hc.2⟩) h (hs'.and hlim)
  have : (𝓝[>] c).NeBot := ⟨mt hc.1 hcs⟩
  exact hs.nhdsWithin_inter_Ioi_neBot

/-- If `f` has a left limit at `a` along `s`, then `leftLimWithin f s` is continuous from the left
at `a` along `s`. No density is needed. -/
@[to_dual /-- If `f` has a right limit at `a` along `s`, then `rightLimWithin f s` is continuous
from the right at `a` along `s`. No density is needed. -/]
theorem continuousWithinAt_leftLimWithin_Iic [RegularSpace Y]
    (h : ∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) :
    ContinuousWithinAt (leftLimWithin f s) (s ∩ Iic a) a := by
  have hcont : ContinuousWithinAt (leftLimWithin f s) (s ∩ Iio a) a :=
    (tendsto_leftLimWithin_of_tendsto h).leftLimWithin_nhdsWithin_Iio
  refine (continuousWithinAt_insert_self.2 hcont).mono fun x hx ↦ ?_
  exact (eq_or_lt_of_le hx.2).imp id fun hxa ↦ ⟨hx.1, hxa⟩

/-- Let `s` be a dense set which contains the points close to `a` on its left that are isolated on
the left. If `f` has a left limit along `s` at `a` and at the points close to `a` on its left, then
`leftLimWithin f s` is continuous from the left at `a`. -/
@[to_dual /-- Let `s` be a dense set which contains the points close to `a` on its right that are
isolated on the right. If `f` has a right limit along `s` at `a` and at the points close to `a` on
its right, then `rightLimWithin f s` is continuous from the right at `a`. -/]
theorem continuousWithinAt_leftLimWithin_Iic_of_dense [RegularSpace Y] (hs : Dense s)
    (hs' : ∀ᶠ c in 𝓝[<] a, 𝓝[<] c = ⊥ → c ∈ s)
    (h : ∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y))
    (hlim : ∀ᶠ c in 𝓝[<] a, ∃ z, Tendsto f (𝓝[s ∩ Iio c] c) (𝓝 z)) :
    ContinuousWithinAt (leftLimWithin f s) (Iic a) a :=
  continuousWithinAt_Iio_iff_Iic.1
    ((tendsto_leftLimWithin_of_tendsto h).leftLimWithin_nhdsLT_of_dense hs hs' hlim)

/-- Regularizing twice from the left along the same set changes nothing, at the points where the
left limit along the set exists. -/
@[to_dual /-- Regularizing twice from the right along the same set changes nothing, at the points
where the right limit along the set exists. -/]
theorem leftLimWithin_leftLimWithin [T3Space Y] (h : ∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) :
    leftLimWithin (leftLimWithin f s) s a = leftLimWithin f s a :=
  ((continuousWithinAt_leftLimWithin_Iic h).mono
    (inter_subset_inter_right s Iio_subset_Iic_self)).leftLimWithin_eq

/-- The function `rightLimWithin f s` has the same left limits along `s` as `f`. -/
@[to_dual /-- The function `leftLimWithin f s` has the same right limits along `s` as `f`. -/]
theorem leftLimWithin_rightLimWithin [T3Space Y] [(𝓝[s ∩ Iio a] a).NeBot]
    (h : ∃ y, Tendsto f (𝓝[s ∩ Iio a] a) (𝓝 y)) :
    leftLimWithin (rightLimWithin f s) s a = leftLimWithin f s a :=
  leftLimWithin_eq_of_tendsto (tendsto_leftLimWithin_of_tendsto h).rightLimWithin_nhdsWithin_Iio

/-- **Càdlàg regularization along a dense set.** Let `s` be a dense set which contains the points
isolated on the right. If `f` has one-sided limits along `s` at every point, then the function
`rightLimWithin f s` of its right limits is càdlàg. -/
theorem isCadlag_rightLimWithin_of_dense [RegularSpace Y] (hs : Dense s)
    (hs' : ∀ c, 𝓝[>] c = ⊥ → c ∈ s)
    (hright : ∀ c, ∃ y, Tendsto f (𝓝[s ∩ Ioi c] c) (𝓝 y))
    (hleft : ∀ c, ∃ y, Tendsto f (𝓝[s ∩ Iio c] c) (𝓝 y)) :
    IsCadlag (rightLimWithin f s) where
  isRightContinuous a := (continuousWithinAt_rightLimWithin_Ici_of_dense hs (.of_forall hs')
    (hright a) (.of_forall hright)).mono Ioi_subset_Ici_self
  tendsto_nhdsLT a := (hleft a).imp fun _ hy ↦
    hy.rightLimWithin_nhdsLT_of_dense hs (.of_forall hs') (.of_forall hright)

end Regularization
