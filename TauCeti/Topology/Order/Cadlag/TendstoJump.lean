/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Order.Basic

/-!
# Families of functions converging to a jump

Let `x i` be functions on a linearly ordered space, indexed by a set with a filter `l`. They
converge to a jump from `a` to `b` at the time `t` (`TauCeti.TendstoJump`) if there are jump times
`s i → t` such that, for `u` near `t`, the value `x i u` is close to `a` if `u < s i` and close to
`b` if `s i ≤ u`. This is what convergence of càdlàg functions in Skorokhod's J1 topology looks like
near a fixed time: the limit may jump at `t`, and the functions `x i` make about the same jump at
slightly different times.

Two families of functions that converge to genuine jumps at `t` (`a ≠ b`) need not make them at the
same times, and then their sums may make two jumps near `t`. Conversely, let the jumps be from `a`
to `b` and from `a'` to `b'`, for a continuous cancellative addition on a Hausdorff space. If the
sums converge to a single jump from `a + a'` to `b + b'` at `t`, then eventually the two families
jump at the same times. This is how the convergence of the coordinates of vector-valued functions
and of their pairwise sums gives that of the functions themselves.

## Main declarations

* `TauCeti.TendstoJump`: convergence to a jump from `a` to `b` at `t`, along jump times `s i`.
* `TauCeti.tendstoJump_self_iff`: for `a = b`, this says that `s i → t` and that `x i u → a` as `i`
  and `u → t` vary.
* `TauCeti.TendstoJump.tendsto_apply_of_lt`, `TauCeti.TendstoJump.tendsto_apply_of_le`: limits of
  the values at times before or after the jump times.
* `TauCeti.TendstoJump.eq_or_eq_of_tendsto_apply`: in a Hausdorff space, along a nontrivial
  filter, values at times tending to `t` can only converge to `a` or to `b`.
* `Topology.IsInducing.tendstoJump_iff` and `TauCeti.tendstoJump_pi_iff`: inducing maps and
  products.
* `TauCeti.TendstoJump.mul` and `TauCeti.TendstoJump.add`: products and sums of functions that
  converge to jumps taking place at the same times.
* `TauCeti.TendstoJump.eventuallyEq_of_mul` and `TauCeti.TendstoJump.eventuallyEq_of_add`: for a
  continuous cancellative operation on a Hausdorff space, two families of functions converging to
  genuine jumps, from `a` to `b` and from `a'` to `b'`, eventually jump at the same times if their
  products converge to a single jump from `a * a'` to `b * b'`, or their sums to a single jump from
  `a + a'` to `b + b'`.

## References

* F. Coquet, J. Mémin and L. Słomiński, *On weak convergence of filtrations*, Séminaire de
  Probabilités XXXV, Lecture Notes in Mathematics 1755, Springer, 2001, pp. 306–328, Lemma 1, where
  the convergence of sums of coordinates gives that of vector-valued functions.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter VI, Proposition 2.2, for the role of common jump times in joint convergence.
-/

public section

open Filter Set Topology

namespace TauCeti

section Preorder

variable {ι X E : Type*} [TopologicalSpace X] [Preorder X] [TopologicalSpace E] {l : Filter ι}
  {x : ι → X → E} {s s' : ι → X} {t : X} {a b : E}

/-- Near the time `t`, the functions `x i` converge along `l` to a jump from `a` to `b` taking place
at the times `s i`: the times `s i` tend to `t`, and `x i u` tends to `a` as `i` and `u → t` vary
with `u < s i`, and to `b` as they vary with `s i ≤ u`. For `a = b` and a linear order, this says
that `s i → t` and that `x i u → a` as `i` and `u → t` vary (`TauCeti.tendstoJump_self_iff`). -/
structure TendstoJump (x : ι → X → E) (l : Filter ι) (s : ι → X) (t : X) (a b : E) : Prop where
  /-- The jump times `s i` tend to `t`. -/
  tendsto_time : Tendsto s l (𝓝 t)
  /-- Before the jump times, the values are close to `a`. -/
  tendsto_left : Tendsto (fun p : ι × X ↦ x p.1 p.2) ((l ×ˢ 𝓝 t) ⊓ 𝓟 {p | p.2 < s p.1}) (𝓝 a)
  /-- From the jump times on, the values are close to `b`. -/
  tendsto_right : Tendsto (fun p : ι × X ↦ x p.1 p.2) ((l ×ˢ 𝓝 t) ⊓ 𝓟 {p | s p.1 ≤ p.2}) (𝓝 b)

/-- Convergence to a jump passes to a smaller filter on the index set. -/
theorem TendstoJump.mono (h : TendstoJump x l s t a b) {l' : Filter ι} (hl : l' ≤ l) :
    TendstoJump x l' s t a b :=
  ⟨h.tendsto_time.mono_left hl,
    h.tendsto_left.mono_left (inf_le_inf_right _ (prod_mono_left _ hl)),
    h.tendsto_right.mono_left (inf_le_inf_right _ (prod_mono_left _ hl))⟩

/-- The values at times `u i → t` before the jump times `s i` tend to the value before the jump. -/
theorem TendstoJump.tendsto_apply_of_lt (h : TendstoJump x l s t a b) {u : ι → X}
    (hu : Tendsto u l (𝓝 t)) (hus : ∀ᶠ i in l, u i < s i) :
    Tendsto (fun i ↦ x i (u i)) l (𝓝 a) :=
  h.tendsto_left.comp (tendsto_inf.2 ⟨tendsto_id.prodMk hu, tendsto_principal.2 hus⟩)

/-- The values at times `u i → t` from the jump times `s i` on tend to the value after the jump. -/
theorem TendstoJump.tendsto_apply_of_le (h : TendstoJump x l s t a b) {u : ι → X}
    (hu : Tendsto u l (𝓝 t)) (hus : ∀ᶠ i in l, s i ≤ u i) :
    Tendsto (fun i ↦ x i (u i)) l (𝓝 b) :=
  h.tendsto_right.comp (tendsto_inf.2 ⟨tendsto_id.prodMk hu, tendsto_principal.2 hus⟩)

/-- Changing the jump times off a set of the filter does not matter. -/
theorem TendstoJump.congr_time (h : TendstoJump x l s t a b) (hs : s =ᶠ[l] s') :
    TendstoJump x l s' t a b := by
  have hs' : ∀ᶠ p : ι × X in l ×ˢ 𝓝 t, s p.1 = s' p.1 := tendsto_fst.eventually hs
  exact ⟨h.tendsto_time.congr' hs,
    h.tendsto_left.mono_left <| eventuallySubset_iff_inf_principal_le.1 <|
      hs'.mono fun p hp hlt ↦ by rwa [mem_ofPred_eq, hp],
    h.tendsto_right.mono_left <| eventuallySubset_iff_inf_principal_le.1 <|
      hs'.mono fun p hp hle ↦ by rwa [mem_ofPred_eq, hp]⟩

/-- For a map `f` that induces the topology of `E`, the functions `x i` converge to a jump from `a`
to `b` exactly when the functions `f ∘ x i` converge to a jump from `f a` to `f b`. -/
theorem _root_.Topology.IsInducing.tendstoJump_iff {F : Type*} [TopologicalSpace F] {f : E → F}
    (hf : IsInducing f) :
    TendstoJump (fun i u ↦ f (x i u)) l s t (f a) (f b) ↔ TendstoJump x l s t a b :=
  ⟨fun h ↦ ⟨h.tendsto_time, hf.tendsto_nhds_iff.2 h.tendsto_left,
    hf.tendsto_nhds_iff.2 h.tendsto_right⟩, fun h ↦ ⟨h.tendsto_time,
    hf.tendsto_nhds_iff.1 h.tendsto_left, hf.tendsto_nhds_iff.1 h.tendsto_right⟩⟩

/-- Functions into a product converge to a jump exactly when their coordinates converge to jumps
taking place at the same times. For an empty product, the times still have to converge. -/
theorem tendstoJump_pi_iff {κ : Type*} {F : κ → Type*} [∀ k, TopologicalSpace (F k)]
    {x : ι → X → ∀ k, F k} {a b : ∀ k, F k} : TendstoJump x l s t a b ↔
      Tendsto s l (𝓝 t) ∧ ∀ k, TendstoJump (fun i u ↦ x i u k) l s t (a k) (b k) :=
  ⟨fun h ↦ ⟨h.tendsto_time, fun k ↦ ⟨h.tendsto_time, tendsto_pi_nhds.1 h.tendsto_left k,
    tendsto_pi_nhds.1 h.tendsto_right k⟩⟩,
  fun h ↦ ⟨h.1, tendsto_pi_nhds.2 fun k ↦ (h.2 k).tendsto_left,
    tendsto_pi_nhds.2 fun k ↦ (h.2 k).tendsto_right⟩⟩

/-- If `x i` and `x' i` converge to jumps from `a` to `b` and from `a'` to `b'` taking place at the
same times, then their products converge to a jump from `a * a'` to `b * b'` at these times. -/
@[to_additive /-- If `x i` and `x' i` converge to jumps from `a` to `b` and from `a'` to `b'` taking
place at the same times, then their sums converge to a jump from `a + a'` to `b + b'` at these
times. -/]
theorem TendstoJump.mul [Mul E] [ContinuousMul E] {x' : ι → X → E} {a' b' : E}
    (h : TendstoJump x l s t a b) (h' : TendstoJump x' l s t a' b') :
    TendstoJump (fun i u ↦ x i u * x' i u) l s t (a * a') (b * b') :=
  ⟨h.tendsto_time, h.tendsto_left.mul h'.tendsto_left, h.tendsto_right.mul h'.tendsto_right⟩

end Preorder

section LinearOrder

variable {ι X E : Type*} [TopologicalSpace X] [LinearOrder X] [TopologicalSpace E] {l : Filter ι}
  {x : ι → X → E} {s s' : ι → X} {t : X} {a b : E}

/-- A jump from `a` to `a` is no jump: the values of the functions near `t` are close to `a`. The
times `s i` still have to tend to `t`. -/
@[simp] theorem tendstoJump_self_iff : TendstoJump x l s t a a ↔
    Tendsto s l (𝓝 t) ∧ Tendsto (fun p : ι × X ↦ x p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 a) := by
  refine ⟨fun h ↦ ⟨h.tendsto_time, ?_⟩, fun h ↦
    ⟨h.1, h.2.mono_left inf_le_left, h.2.mono_left inf_le_left⟩⟩
  exact (h.tendsto_left.if (by simpa only [not_lt] using h.tendsto_right)).congr fun _ ↦ ite_self _

/-- In a Hausdorff space, if the values at some times `u i → t` converge along a nontrivial filter,
their limit is one of the two sides of the jump. -/
theorem TendstoJump.eq_or_eq_of_tendsto_apply [T2Space E] [l.NeBot] (h : TendstoJump x l s t a b)
    {u : ι → X} {c : E} (hu : Tendsto u l (𝓝 t)) (hc : Tendsto (fun i ↦ x i (u i)) l (𝓝 c)) :
    c = a ∨ c = b := by
  by_cases hfr : ∃ᶠ i in l, u i < s i
  · have : (l ⊓ 𝓟 {i | u i < s i}).NeBot := frequently_mem_iff_neBot.1 hfr
    exact .inl <| tendsto_nhds_unique (hc.mono_left inf_le_left) <|
      (h.mono inf_le_left).tendsto_apply_of_lt (hu.mono_left inf_le_left)
        (mem_inf_of_right (mem_principal_self _))
  · exact .inr <| tendsto_nhds_unique hc <|
      h.tendsto_apply_of_le hu ((not_frequently.1 hfr).mono fun _ ↦ not_lt.1)

/-- If `x i` jumps before `x' i` frequently along `l`, then `φ (x i u) (x' i u)` takes values close
to `φ b a'` between the two times. So if these functions converge to a single jump, then `φ b a'` is
one of its two sides. -/
private theorem TendstoJump.eq_or_eq_of_frequently_lt {F G : Type*} [TopologicalSpace F]
    [TopologicalSpace G] [T2Space G] {φ : E → F → G} (hφ : Continuous φ.uncurry)
    {x' : ι → X → F} {s'' : ι → X} {a' b' : F} {c d : G} (h : TendstoJump x l s t a b)
    (h' : TendstoJump x' l s' t a' b')
    (hφx : TendstoJump (fun i u ↦ φ (x i u) (x' i u)) l s'' t c d) (hlt : ∃ᶠ i in l, s i < s' i) :
    φ b a' = c ∨ φ b a' = d := by
  have : (l ⊓ 𝓟 {i | s i < s' i}).NeBot := frequently_mem_iff_neBot.1 hlt
  have hs := h.tendsto_time.mono_left (inf_le_left (b := 𝓟 {i | s i < s' i}))
  have hb := (h.mono inf_le_left).tendsto_apply_of_le hs (.of_forall fun _ ↦ le_rfl)
  have ha' := (h'.mono inf_le_left).tendsto_apply_of_lt hs (mem_inf_of_right (mem_principal_self _))
  exact (hφx.mono inf_le_left).eq_or_eq_of_tendsto_apply hs
    ((hφ.tendsto (b, a')).comp (hb.prodMk_nhds ha'))

/-- **Jumps of a product determine whether the factors jump together.** Let `x i` and `x' i` take
values in a Hausdorff space with a continuous cancellative multiplication, and converge to genuine
jumps at `t`, taking place at the times `s i` and `s' i`. If their products converge to a single
jump between the products of the limits, then eventually `s i = s' i`. Otherwise the products would
take, between the two times, values close to `b * a'` or to `a * b'`, which by cancellation are
neither of the two sides of that jump. -/
@[to_additive /-- **Jumps of a sum determine whether the summands jump together.** Let `x i` and
`x' i` take values in a Hausdorff space with a continuous cancellative addition, and converge to
genuine jumps at `t`, taking place at the times `s i` and `s' i`. If their sums converge to a single
jump between the sums of the limits, then eventually `s i = s' i`. Otherwise the sums would take,
between the two times, values close to `b + a'` or to `a + b'`, which by cancellation are neither of
the two sides of that jump. -/]
theorem TendstoJump.eventuallyEq_of_mul {G : Type*} [TopologicalSpace G] [T2Space G] [Mul G]
    [IsCancelMul G] [ContinuousMul G] {x x' : ι → X → G} {s'' : ι → X} {a b a' b' : G}
    (h : TendstoJump x l s t a b) (h' : TendstoJump x' l s' t a' b')
    (hmul : TendstoJump (fun i u ↦ x i u * x' i u) l s'' t (a * a') (b * b'))
    (hab : a ≠ b) (hab' : a' ≠ b') : s =ᶠ[l] s' := by
  by_contra hne
  rcases frequently_or_distrib.1 ((not_eventually.1 hne).mono fun _ ↦ lt_or_gt_of_ne) with hlt | hlt
  · rcases h.eq_or_eq_of_frequently_lt continuous_mul h' hmul hlt with h | h
    · exact hab (mul_right_cancel h).symm
    · exact hab' (mul_left_cancel h)
  · rcases h'.eq_or_eq_of_frequently_lt (φ := fun v u ↦ u * v) (continuous_snd.mul continuous_fst) h
      hmul hlt with h | h
    · exact hab' (mul_left_cancel h).symm
    · exact hab (mul_right_cancel h)

end LinearOrder

end TauCeti
