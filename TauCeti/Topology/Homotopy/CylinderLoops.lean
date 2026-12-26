/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CompactConvergence.Postcomp
public import TauCeti.Topology.Homotopy.OfPath
public import TauCeti.Topology.Homotopy.TimeReparam
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# The free homotopy of loops swept out by a cylinder

The loops `t ↦ u(s, t)` of a continuous map `u` of `ℝ × ℝ` (`TauCeti.cylinderLoops`), with
`u(s, 0) = u(s, 1)`, which converge in `C(I, M)` to loops `γ₀` as `s → -∞` and `γ₁` as `s → ∞`,
sweep out a free homotopy of loops from `γ₁` to `γ₀` (`TauCeti.cylinderLoopHomotopy`): from the
positive end, the input of a Floer cylinder, to the negative end, its output. A stationary
cylinder `u(s, t) = γ(t)` sweeps out the constant homotopy
(`TauCeti.cylinderLoopHomotopy_eq_refl`).

Convergence of the loops in `C(I, M)` is uniform convergence after an inducing map `e : M → F`
into a uniform space (`TauCeti.tendsto_cylinderLoops_of_tendstoUniformly`), and follows from the
convergence of `u(s, t')` as `s` tends to the end and `t' → t` together
(`TauCeti.tendsto_cylinderLoops_of_forall_tendsto`). The free homotopy swept out by the image of a
cylinder under a continuous map is the image of the one swept out by the cylinder
(`TauCeti.cylinderLoopHomotopy_apply_of_apply`).

Reading a cylinder through a map `φ` of its longitudinal coordinate, as `(s, t) ↦ u (φ s, t)`,
reads the free homotopy it sweeps out along the path traced by `s ↦ sigmoid (φ s)`
(`Path.ofTendstoAtBotAtTop_comp_apply`). So a translated cylinder sweeps out the free homotopy of
`u` with its time reparametrized
(`TauCeti.exists_cylinderLoopHomotopy_comp_add_eq_reparamTime`), and cutting `u` at a height `L`
into its upper half `(s, t) ↦ u (max s L, t)` and its lower half `(s, t) ↦ u (min s L, t)` splits
that free homotopy, up to a reparametrization of time, into the concatenation of the free homotopies
of the two halves (`TauCeti.exists_cylinderLoopHomotopy_trans_eq_reparamTime`).

## Main definitions

* `TauCeti.cylinderLoops`: the loops of a map of the cylinder.
* `TauCeti.cylinderLoopHomotopy`: the free homotopy of loops a cylinder sweeps out between its two
  asymptotic loops.

## Main results

* `TauCeti.tendsto_cylinderLoops_of_tendstoUniformly`: uniform convergence of the loops after an
  inducing map into a uniform space is convergence in `C(I, M)`.
* `TauCeti.tendsto_cylinderLoops_of_forall_tendsto`: convergence jointly with the angle, at every
  angle, is convergence in `C(I, M)`.
* `TauCeti.cylinderLoopHomotopy_eq_refl`: a stationary cylinder sweeps out the constant homotopy.
* `TauCeti.cylinderLoopHomotopy_apply_of_apply`: the free homotopy of the image of a cylinder is the
  image of its free homotopy.
* `TauCeti.exists_cylinderLoopHomotopy_comp_add_eq_reparamTime`: translating a cylinder
  reparametrizes the time of its free homotopy.
* `TauCeti.exists_cylinderLoopHomotopy_trans_eq_reparamTime`: cutting a cylinder at a height
  splits its free homotopy into those of its two halves, up to a reparametrization of time.
-/

public section

noncomputable section

open ContinuousMap Filter Set Topology

namespace TauCeti

variable {M : Type*} [TopologicalSpace M]

/-- The **loops of a map of the cylinder**: for a continuous `u : ℝ × ℝ → M`, the continuous family
of maps `t ↦ u(s, t)` of the unit interval, `s ∈ ℝ`. -/
def cylinderLoops (u : ℝ × ℝ → M) (hu : Continuous u) : C(ℝ, C(unitInterval, M)) :=
  ContinuousMap.curry ⟨fun q : ℝ × unitInterval => u (q.1, q.2), by fun_prop⟩

@[simp]
theorem cylinderLoops_apply (u : ℝ × ℝ → M) (hu : Continuous u) (s : ℝ) (t : unitInterval) :
    cylinderLoops u hu s t = u (s, t) :=
  (rfl)

variable {u : ℝ × ℝ → M} {a b : M} {γ₀ : Path a a} {γ₁ : Path b b}

/-- A map of the plane of period one in its second coordinate agrees on the two edges `t = 0` and
`t = 1` of the strip `ℝ × [0, 1]`, so its loops `t ↦ u(s, t)` are closed. -/
theorem apply_mk_zero_eq_apply_mk_one {X : Type*} {u : ℝ × ℝ → X}
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (s : ℝ) : u (s, 0) = u (s, 1) := by
  simpa only [zero_add] using (hup (s, 0)).symm

/-- The loops of a map of the cylinder with `u(s, 0) = u(s, 1)` are closed. -/
theorem cylinderLoops_apply_zero_eq_apply_one (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1)) (s : ℝ) :
    cylinderLoops u hu s 0 = cylinderLoops u hu s 1 := by
  simpa using hper s

/-- **Convergence of the loops of a cylinder through an inducing map.** If the loops
`t ↦ u(s, t)` converge along a filter `l` to a curve `x` uniformly after an inducing map `e` into a
uniform space, then they converge along `l` in `C(I, M)` to every loop `γ` that agrees with `x` on
the unit interval. -/
theorem tendsto_cylinderLoops_of_tendstoUniformly {F : Type*} [UniformSpace F] {e : M → F}
    (he : IsInducing e) (hu : Continuous u) {l : Filter ℝ} {x : ℝ → M} {γ : C(unitInterval, M)}
    (hγ : ∀ t : unitInterval, γ t = x t)
    (hconv : TendstoUniformly (fun s (t : ℝ) => e (u (s, t))) (e ∘ x) l) :
    Tendsto (cylinderLoops u hu) l (𝓝 γ) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly_comp he]
  have hγe : e ∘ γ = (e ∘ x) ∘ fun t : unitInterval => (t : ℝ) :=
    funext fun t => by simp [hγ]
  rw [hγe]
  exact hconv.comp fun t : unitInterval => (t : ℝ)

/-- **Convergence of the loops of a cylinder from joint convergence.** If for every `t` in the unit
interval `u(s, t')` tends to `γ(t)` as `s` runs along a filter `l` and `t' → t` in the unit
interval, then the loops `t ↦ u(s, t)` converge along `l` in `C(I, M)` to `γ`. -/
theorem tendsto_cylinderLoops_of_forall_tendsto (hu : Continuous u) {l : Filter ℝ}
    {γ : C(unitInterval, M)}
    (h : ∀ t : unitInterval, Tendsto (fun z : ℝ × unitInterval ↦ u (z.1, z.2)) (l ×ˢ 𝓝 t)
      (𝓝 (γ t))) :
    Tendsto (cylinderLoops u hu) l (𝓝 γ) := by
  refine tendsto_nhds_compactOpen.2 fun K hK U hU hKU ↦ ?_
  have h' : ∀ᶠ z : ℝ × unitInterval in l ×ˢ 𝓝ˢ K, u (z.1, z.2) ∈ U := by
    rw [hK.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    exact fun t ht ↦ (h t).eventually (hU.mem_nhds (hKU ht))
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 h'
  refine hp.mono fun s hs t ht ↦ ?_
  rw [cylinderLoops_apply]
  exact hpq hs (hq.self_of_nhdsSet t ht)

/-- **The free homotopy of loops swept out by a cylinder.** Let `u : ℝ × ℝ → M` be continuous with
`u(s, 0) = u(s, 1)` for every `s`, whose loops `t ↦ u(s, t)` converge in `C(I, M)` to a loop `γ₀` as
`s → -∞` and to a loop `γ₁` as `s → ∞`. Then the loops of `u` form a free homotopy of loops from
`γ₁` to `γ₀`: from the positive end, the input of a Floer cylinder, to its negative end, the output.
It is the reverse of the homotopy `ContinuousMap.HomotopyWith.ofTendstoAtBotAtTop` swept out by the
loops in increasing `s`. -/
def cylinderLoopHomotopy (hu : Continuous u) (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ₁.toContinuousMap)) :
    HomotopyWith γ₁.toContinuousMap γ₀.toContinuousMap fun g => g 0 = g 1 :=
  (HomotopyWith.ofTendstoAtBotAtTop (cylinderLoops u hu).continuous h₀ h₁
    (cylinderLoops_apply_zero_eq_apply_one hu hper) (by simp) (by simp)).symm

/-- The free homotopy of loops swept out by a cylinder passes through the loop of `u` at height `s`
at the parameter `1 - sigmoid s`. -/
@[simp]
theorem cylinderLoopHomotopy_apply_symm_sigmoid (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ₁.toContinuousMap)) (s : ℝ)
    (t : unitInterval) :
    cylinderLoopHomotopy hu hper h₀ h₁ (unitInterval.symm (unitInterval.sigmoid s), t) =
      u (s, t) := by
  rw [cylinderLoopHomotopy, HomotopyWith.symm_apply, unitInterval.symm_symm,
    HomotopyWith.ofTendstoAtBotAtTop_apply_sigmoid, cylinderLoops_apply]

/-- **A stationary cylinder sweeps out the constant homotopy.** If every loop of `u` is the loop
`γ`, the free homotopy of loops swept out by `u` from `γ` to itself is constant. -/
theorem cylinderLoopHomotopy_eq_refl {γ : Path a a} (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ.toContinuousMap))
    (hu_eq : ∀ s (t : unitInterval), u (s, t) = γ t) :
    cylinderLoopHomotopy hu hper h₀ h₁ =
      HomotopyWith.refl (P := fun g : C(unitInterval, M) => g 0 = g 1) γ.toContinuousMap
        (γ.source.trans γ.target.symm) := by
  rw [cylinderLoopHomotopy,
    HomotopyWith.ofTendstoAtBotAtTop_eq_refl _ _ _ _ _ _ fun s => ContinuousMap.ext (hu_eq s)]
  ext x
  simp

/-- **The free homotopy of the image of a cylinder.** If `u = v ∘ u'` for a continuous map `v`, and
the asymptotic loops of `u` are the images under `v` of those of `u'`, the free homotopy of loops
swept out by `u` is pointwise the image under `v` of the one swept out by `u'`. -/
theorem cylinderLoopHomotopy_apply_of_apply {Z : Type*} [TopologicalSpace Z] (v : C(Z, M))
    {u' : ℝ × ℝ → Z} (h : ∀ z, u z = v (u' z)) (hu : Continuous u) (hu' : Continuous u')
    (hper : ∀ s, u (s, 0) = u (s, 1)) (hper' : ∀ s, u' (s, 0) = u' (s, 1)) {a' b' : Z}
    {Γ₀ : Path a' a'} {Γ₁ : Path b' b'}
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ₁.toContinuousMap))
    (h₀' : Tendsto (cylinderLoops u' hu') atBot (𝓝 Γ₀.toContinuousMap))
    (h₁' : Tendsto (cylinderLoops u' hu') atTop (𝓝 Γ₁.toContinuousMap))
    (hγ₀ : ∀ t, γ₀ t = v (Γ₀ t)) (hγ₁ : ∀ t, γ₁ t = v (Γ₁ t)) (p : unitInterval × unitInterval) :
    cylinderLoopHomotopy hu hper h₀ h₁ p = v (cylinderLoopHomotopy hu' hper' h₀' h₁' p) := by
  obtain ⟨τ, t⟩ := p
  rcases unitInterval.eq_zero_or_eq_one_or_exists_eq_symm_sigmoid τ with rfl | rfl | ⟨s, rfl⟩
  · simpa using hγ₁ t
  · simpa using hγ₀ t
  · rw [cylinderLoopHomotopy_apply_symm_sigmoid, cylinderLoopHomotopy_apply_symm_sigmoid, h]

/-! ### Translating and cutting a cylinder -/

/-- The loops of the cylinder `(s, t) ↦ u (φ s, t)` are the loops of `u` at the heights `φ s`. -/
theorem cylinderLoops_comp_apply {φ : ℝ → ℝ} (hu : Continuous u)
    (hu' : Continuous fun z : ℝ × ℝ ↦ u (φ z.1, z.2)) (s : ℝ) :
    cylinderLoops (fun z : ℝ × ℝ ↦ u (φ z.1, z.2)) hu' s = cylinderLoops u hu (φ s) :=
  (rfl)

/-- **Limits of the loops of a reparametrized cylinder.** If `φ` tends to `l'` along `l` and the
loops of `u` tend to `γ` along `l'`, the loops of `(s, t) ↦ u (φ s, t)` tend to `γ` along `l`. -/
theorem tendsto_cylinderLoops_comp {φ : ℝ → ℝ} (hu : Continuous u)
    (hu' : Continuous fun z : ℝ × ℝ ↦ u (φ z.1, z.2)) {l l' : Filter ℝ} {γ : C(unitInterval, M)}
    (hφ : Tendsto φ l l') (hγ : Tendsto (cylinderLoops u hu) l' (𝓝 γ)) :
    Tendsto (cylinderLoops (fun z : ℝ × ℝ ↦ u (φ z.1, z.2)) hu') l (𝓝 γ) :=
  (hγ.comp hφ).congr fun s ↦ (cylinderLoops_comp_apply hu hu' s).symm

/-- **Limits of the loops of an eventually stationary reparametrized cylinder.** If `φ` is
eventually equal to `L` along `l`, the loops of `(s, t) ↦ u (φ s, t)` tend along `l` to any loop `γ`
that is the loop of `u` at the height `L`. -/
theorem tendsto_cylinderLoops_comp_of_eventually_eq {φ : ℝ → ℝ}
    (hu' : Continuous fun z : ℝ × ℝ ↦ u (φ z.1, z.2)) {l : Filter ℝ} {L : ℝ}
    (hφ : ∀ᶠ s in l, φ s = L) {γ : C(unitInterval, M)} (hγ : ∀ t, γ t = u (L, t)) :
    Tendsto (cylinderLoops (fun z : ℝ × ℝ ↦ u (φ z.1, z.2)) hu') l (𝓝 γ) :=
  tendsto_const_nhds.congr' <| hφ.mono fun s hs ↦ ContinuousMap.ext fun t ↦ by simp [hs, hγ]

/-- The free homotopy swept out by the cylinder `(s, t) ↦ u (φ s, t)` is the one swept out by `u`,
read along the path traced by `s ↦ sigmoid (φ s)`; `cylinderLoopHomotopy` runs from `+∞` to `-∞`,
whence the reversals `unitInterval.symm`. -/
private theorem cylinderLoopHomotopy_comp_apply {φ : ℝ → ℝ} {a' b' : M} {γ₀' : Path a' a'}
    {γ₁' : Path b' b'} (hu : Continuous u) (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ₁.toContinuousMap))
    (hu' : Continuous fun z : ℝ × ℝ ↦ u (φ z.1, z.2)) (hper' : ∀ s, u (φ s, 0) = u (φ s, 1))
    (h₀' : Tendsto (cylinderLoops (fun z : ℝ × ℝ ↦ u (φ z.1, z.2)) hu') atBot
      (𝓝 γ₀'.toContinuousMap))
    (h₁' : Tendsto (cylinderLoops (fun z : ℝ × ℝ ↦ u (φ z.1, z.2)) hu') atTop
      (𝓝 γ₁'.toContinuousMap))
    {α β : unitInterval} (hρ : Continuous fun s ↦ unitInterval.sigmoid (φ s))
    (hα : Tendsto (fun s ↦ unitInterval.sigmoid (φ s)) atBot (𝓝 α))
    (hβ : Tendsto (fun s ↦ unitInterval.sigmoid (φ s)) atTop (𝓝 β))
    (hα' : Path.ofTendstoAtBotAtTop (cylinderLoops u hu).continuous h₀ h₁ α = γ₀'.toContinuousMap)
    (hβ' : Path.ofTendstoAtBotAtTop (cylinderLoops u hu).continuous h₀ h₁ β = γ₁'.toContinuousMap)
    (τ t : unitInterval) :
    cylinderLoopHomotopy hu' hper' h₀' h₁' (τ, t) =
      cylinderLoopHomotopy hu hper h₀ h₁
        (unitInterval.symm (Path.ofTendstoAtBotAtTop hρ hα hβ (unitInterval.symm τ)), t) := by
  simp only [cylinderLoopHomotopy, HomotopyWith.symm_apply,
    HomotopyWith.ofTendstoAtBotAtTop_apply, unitInterval.symm_symm]
  rw [Path.ofTendstoAtBotAtTop_comp_apply (cylinderLoops u hu).continuous h₀ h₁
    (cylinderLoops _ hu').continuous h₀' h₁' hρ hα hβ (cylinderLoops_comp_apply hu hu') hα' hβ']

/-- **Translating a cylinder reparametrizes the free homotopy it sweeps out.** The free homotopy
of loops swept out by the translated cylinder `(s, t) ↦ u (s + c, t)` is the one swept out by `u`
with its time reparametrized by a continuous self-map of the unit interval fixing `0` and `1`. -/
theorem exists_cylinderLoopHomotopy_comp_add_eq_reparamTime (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ₁.toContinuousMap)) (c : ℝ) :
    ∃ (r : unitInterval → unitInterval) (hr : Continuous r) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1),
      cylinderLoopHomotopy (u := fun z : ℝ × ℝ ↦ u (z.1 + c, z.2)) (by fun_prop)
          (fun s ↦ hper (s + c))
          (tendsto_cylinderLoops_comp hu _ (tendsto_atBot_add_const_right _ c tendsto_id) h₀)
          (tendsto_cylinderLoops_comp hu _ (tendsto_atTop_add_const_right _ c tendsto_id) h₁) =
        (cylinderLoopHomotopy hu hper h₀ h₁).reparamTime r hr hr₀ hr₁ := by
  have hu' : Continuous fun z : ℝ × ℝ ↦ u (z.1 + c, z.2) := by fun_prop
  -- the path `ρ` traced by `s ↦ sigmoid (s + c)` runs from `0` to `1`
  have hρ : Continuous fun s ↦ unitInterval.sigmoid (s + c) := by fun_prop
  have hα : Tendsto (fun s ↦ unitInterval.sigmoid (s + c)) atBot (𝓝 0) :=
    unitInterval.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ c tendsto_id)
  have hβ : Tendsto (fun s ↦ unitInterval.sigmoid (s + c)) atTop (𝓝 1) :=
    unitInterval.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ c tendsto_id)
  let ρ := (Path.ofTendstoAtBotAtTop hρ hα hβ).symm.map unitInterval.continuous_symm
  refine ⟨ρ, ρ.continuous, by simp [ρ], by simp [ρ], ?_⟩
  ext ⟨τ, t⟩
  rw [HomotopyWith.reparamTime_apply, cylinderLoopHomotopy_comp_apply hu hper h₀ h₁ hu'
    (fun s ↦ hper (s + c))
    (tendsto_cylinderLoops_comp hu hu' (tendsto_atBot_add_const_right _ c tendsto_id) h₀)
    (tendsto_cylinderLoops_comp hu hu' (tendsto_atTop_add_const_right _ c tendsto_id) h₁)
    hρ hα hβ (by simp) (by simp)]
  simp [ρ]

/-- **Cutting a cylinder at a height splits the free homotopy it sweeps out.** Cut the cylinder `u`
at the height `L`, whose loop is `γ`: the upper half `(s, t) ↦ u (max s L, t)` sweeps out a free
homotopy of loops from `γ₁` to `γ`, and the lower half `(s, t) ↦ u (min s L, t)` one from `γ` to
`γ₀`. Their concatenation is the free homotopy swept out by `u`, with its time reparametrized by a
continuous self-map of the unit interval fixing `0` and `1`. -/
theorem exists_cylinderLoopHomotopy_trans_eq_reparamTime (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ₁.toContinuousMap)) (L : ℝ) {z : M}
    {γ : Path z z} (hγ : ∀ t : unitInterval, γ t = u (L, t)) :
    ∃ (r : unitInterval → unitInterval) (hr : Continuous r) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1),
      (cylinderLoopHomotopy (u := fun w : ℝ × ℝ ↦ u (max w.1 L, w.2)) (by fun_prop)
          (fun s ↦ hper (max s L))
          (tendsto_cylinderLoops_comp_of_eventually_eq _
            ((eventually_le_atBot L).mono fun _ ↦ max_eq_right) hγ)
          (tendsto_cylinderLoops_comp hu _
            (tendsto_atTop_mono (fun s ↦ le_max_left s L) tendsto_id) h₁)).trans
        (cylinderLoopHomotopy (u := fun w : ℝ × ℝ ↦ u (min w.1 L, w.2)) (by fun_prop)
          (fun s ↦ hper (min s L))
          (tendsto_cylinderLoops_comp hu _
            (tendsto_atBot_mono (fun s ↦ min_le_left s L) tendsto_id) h₀)
          (tendsto_cylinderLoops_comp_of_eventually_eq _
            ((eventually_ge_atTop L).mono fun _ ↦ min_eq_right) hγ)) =
        (cylinderLoopHomotopy hu hper h₀ h₁).reparamTime r hr hr₀ hr₁ := by
  have huMax : Continuous fun w : ℝ × ℝ ↦ u (max w.1 L, w.2) := by fun_prop
  have huMin : Continuous fun w : ℝ × ℝ ↦ u (min w.1 L, w.2) := by fun_prop
  -- the loop of `u` at the height `L`, at the time `sigmoid L` of the path its loops trace
  have hL : Path.ofTendstoAtBotAtTop (cylinderLoops u hu).continuous h₀ h₁
      (unitInterval.sigmoid L) = γ.toContinuousMap := by
    ext t
    simp [hγ]
  -- the paths traced by `s ↦ sigmoid (max s L)` and `s ↦ sigmoid (min s L)`
  have hρMax : Continuous fun s ↦ unitInterval.sigmoid (max s L) := by fun_prop
  have hαMax : Tendsto (fun s ↦ unitInterval.sigmoid (max s L)) atBot
      (𝓝 (unitInterval.sigmoid L)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot L] with s hs
      rw [max_eq_right hs])
  have hβMax : Tendsto (fun s ↦ unitInterval.sigmoid (max s L)) atTop (𝓝 1) :=
    unitInterval.tendsto_sigmoid_atTop.comp
      (tendsto_atTop_mono (fun s ↦ le_max_left s L) tendsto_id)
  have hρMin : Continuous fun s ↦ unitInterval.sigmoid (min s L) := by fun_prop
  have hαMin : Tendsto (fun s ↦ unitInterval.sigmoid (min s L)) atBot (𝓝 0) :=
    unitInterval.tendsto_sigmoid_atBot.comp
      (tendsto_atBot_mono (fun s ↦ min_le_left s L) tendsto_id)
  have hβMin : Tendsto (fun s ↦ unitInterval.sigmoid (min s L)) atTop
      (𝓝 (unitInterval.sigmoid L)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop L] with s hs
      rw [min_eq_right hs])
  let ρ :=
    ((Path.ofTendstoAtBotAtTop hρMax hαMax hβMax).symm.map unitInterval.continuous_symm).trans
      ((Path.ofTendstoAtBotAtTop hρMin hαMin hβMin).symm.map unitInterval.continuous_symm)
  refine ⟨ρ, ρ.continuous, by simp [ρ], by simp [ρ], ?_⟩
  ext ⟨τ, t⟩
  rw [HomotopyWith.trans_apply, HomotopyWith.reparamTime_apply, Path.trans_apply]
  split_ifs
  · rw [cylinderLoopHomotopy_comp_apply hu hper h₀ h₁ huMax (fun s ↦ hper (max s L))
      (tendsto_cylinderLoops_comp_of_eventually_eq huMax
        ((eventually_le_atBot L).mono fun _ ↦ max_eq_right) hγ)
      (tendsto_cylinderLoops_comp hu huMax
        (tendsto_atTop_mono (fun s ↦ le_max_left s L) tendsto_id) h₁)
      hρMax hαMax hβMax hL (by simp)]
    simp
  · rw [cylinderLoopHomotopy_comp_apply hu hper h₀ h₁ huMin (fun s ↦ hper (min s L))
      (tendsto_cylinderLoops_comp hu huMin
        (tendsto_atBot_mono (fun s ↦ min_le_left s L) tendsto_id) h₀)
      (tendsto_cylinderLoops_comp_of_eventually_eq huMin
        ((eventually_ge_atTop L).mono fun _ ↦ min_eq_right) hγ)
      hρMin hαMin hβMin (by simp) hL]
    simp

end TauCeti
