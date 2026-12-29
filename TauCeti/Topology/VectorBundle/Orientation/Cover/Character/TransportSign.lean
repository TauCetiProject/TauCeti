/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Cover.Character.Basic

/-!
# The sign of orientation transport between chosen orientations

Let `E → B` be a real vector bundle of rank `card ι`, let `γ` be a path in `B` from `b₀` to `b₁`,
and let `o₀` and `o₁` be orientations of the fibres over its ends. Transport along `γ` carries `o₀`
either to `o₁` or to `-o₁`. The **transport sign**
`TauCeti.VectorBundleOrientationCover.transportSign E hι γ o₀ o₁ : ℤˣ` is `1` in the first case and
`-1` in the second. It is the monodromy of the orientation local system written in chosen generators
of its fibres: it is multiplicative under concatenation (`transportSign_trans`), changes sign with
either orientation, and is the orientation character on loops
(`orientationCharacter_fromPath_eq_transportSign`).

If `θ : B → B` is homotopic to the identity and sends two points `p` and `q` to the same point `b`,
then the image under `θ` of a path from `p` to `q` is a loop at `b`. Its orientation character is
the transport sign of the path, corrected by the **trace signs** of `p` and `q`, the transport signs
of their traces under the homotopy (`traceSign`, `orientationCharacter_fromPath_map_eq_mul`). For a
collapse of a manifold which sends the critical points of a Morse function to the base point, this
computes the holonomy of the orientation local system along trajectories from local orientations.

## Main definitions

* `TauCeti.VectorBundleOrientationCover.transportSign`: the sign of transport along a path.
* `TauCeti.VectorBundleOrientationCover.traceSign`: the sign of transport along the trace of a point
  under a homotopy from the identity.

## Main results

* `TauCeti.VectorBundleOrientationCover.transportSign_trans`: multiplicativity.
* `TauCeti.VectorBundleOrientationCover.orientationCharacter_fromPath_eq_transportSign`: on loops
  the transport sign is the orientation character.
* `TauCeti.VectorBundleOrientationCover.orientationCharacter_fromPath_map_eq_mul`: the orientation
  character of the image of a path under a map homotopic to the identity.
* `TauCeti.VectorBundleOrientation.transportSign_eq_one`: between the orientations given by an
  orientation of the bundle, all transport signs are `1`.
* `TauCeti.VectorBundleOrientation.transportSign_eq_ite`,
  `TauCeti.VectorBundleOrientation.traceSign_eq_ite`: on an oriented bundle the transport and trace
  signs compare an orientation with that of the bundle.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the orientation double cover and `w₁`).
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti

namespace VectorBundleOrientationCover

section Basic

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι]

variable (E) in
open scoped Classical in
/-- The **transport sign** of a path `γ` from `b₀` to `b₁`, for orientations `o₀` of `E b₀` and `o₁`
of `E b₁`: it is `1` if transport of orientations along `γ` carries `o₀` to `o₁`, and `-1` if it
carries `o₀` to the opposite of `o₁`. -/
def transportSign (hι : Fintype.card ι = finrank ℝ F) {b₀ b₁ : B} (γ : Path b₀ b₁)
    (o₀ : Orientation ℝ (E b₀) ι) (o₁ : Orientation ℝ (E b₁) ι) : ℤˣ :=
  if orientationTransport E hι γ o₀ = o₁ then 1 else -1

variable (hι : Fintype.card ι = finrank ℝ F) {b₀ b₁ b₂ : B}

open scoped Classical in
/-- The defining formula of the transport sign. -/
theorem transportSign_def (γ : Path b₀ b₁) (o₀ : Orientation ℝ (E b₀) ι)
    (o₁ : Orientation ℝ (E b₁) ι) :
    transportSign E hι γ o₀ o₁ = if orientationTransport E hι γ o₀ = o₁ then 1 else -1 :=
  (rfl)

/-- The transport sign is `1` exactly when transport carries the first orientation to the second. -/
theorem transportSign_eq_one_iff {γ : Path b₀ b₁} {o₀ : Orientation ℝ (E b₀) ι}
    {o₁ : Orientation ℝ (E b₁) ι} :
    transportSign E hι γ o₀ o₁ = 1 ↔ orientationTransport E hι γ o₀ = o₁ := by
  rw [transportSign_def]
  split_ifs with h <;> simp [h]

/-- The sign of transport from an orientation to its image is `1`. -/
@[simp]
theorem transportSign_orientationTransport (γ : Path b₀ b₁) (o₀ : Orientation ℝ (E b₀) ι) :
    transportSign E hι γ o₀ (orientationTransport E hι γ o₀) = 1 :=
  (transportSign_eq_one_iff hι).2 rfl

/-- The transport sign of a constant path compares the two orientations of the fibre. -/
@[simp]
theorem transportSign_refl (b : B) (o o' : Orientation ℝ (E b) ι) [Decidable (o = o')] :
    transportSign E hι (Path.refl b) o o' = if o = o' then 1 else -1 := by
  simp only [transportSign_def, orientationTransport_refl, Equiv.refl_apply]

/-- Homotopic paths have the same transport signs. -/
theorem transportSign_eq_of_homotopic {γ γ' : Path b₀ b₁} (h : γ.Homotopic γ')
    (o₀ : Orientation ℝ (E b₀) ι) (o₁ : Orientation ℝ (E b₁) ι) :
    transportSign E hι γ o₀ o₁ = transportSign E hι γ' o₀ o₁ := by
  rw [transportSign_def, transportSign_def, orientationTransport_eq_of_homotopic hι h]

/-- The transport sign is `-1` exactly when transport carries the first orientation to the opposite
of the second. -/
theorem transportSign_eq_neg_one_iff {γ : Path b₀ b₁} {o₀ : Orientation ℝ (E b₀) ι}
    {o₁ : Orientation ℝ (E b₁) ι} :
    transportSign E hι γ o₀ o₁ = -1 ↔ orientationTransport E hι γ o₀ = -o₁ := by
  rw [transportSign_def]
  have hor : orientationTransport E hι γ o₀ = o₁ ∨ orientationTransport E hι γ o₀ = -o₁ :=
    (eq_or_eq_deck (F := F) (p := ⟨b₁, o₁⟩) (q := ⟨b₁, orientationTransport E hι γ o₀⟩) hι rfl).imp
      mk_eq_mk_iff.1 fun h ↦ mk_eq_mk_iff.1 (h.trans (deck_apply _))
  rcases hor with h | h
  · simp [h, Module.Ray.ne_neg_self o₁]
  · simp [h, (Module.Ray.ne_neg_self o₁).symm]

/-- Reversing the orientation at the end of a path reverses the transport sign. -/
@[simp]
theorem transportSign_neg_right (γ : Path b₀ b₁) (o₀ : Orientation ℝ (E b₀) ι)
    (o₁ : Orientation ℝ (E b₁) ι) :
    transportSign E hι γ o₀ (-o₁) = -transportSign E hι γ o₀ o₁ := by
  rcases Int.units_eq_one_or (transportSign E hι γ o₀ o₁) with h | h
  · have h' : orientationTransport E hι γ o₀ = - -o₁ :=
      ((transportSign_eq_one_iff hι).1 h).trans (neg_neg o₁).symm
    rw [h, (transportSign_eq_neg_one_iff hι).2 h']
  · rw [h, neg_neg, transportSign_eq_one_iff, ← transportSign_eq_neg_one_iff, h]

/-- Reversing the orientation at the start of a path reverses the transport sign. -/
@[simp]
theorem transportSign_neg_left (γ : Path b₀ b₁) (o₀ : Orientation ℝ (E b₀) ι)
    (o₁ : Orientation ℝ (E b₁) ι) :
    transportSign E hι γ (-o₀) o₁ = -transportSign E hι γ o₀ o₁ := by
  rcases Int.units_eq_one_or (transportSign E hι γ o₀ o₁) with h | h
  · rw [h, transportSign_eq_neg_one_iff, orientationTransport_neg,
      (transportSign_eq_one_iff hι).1 h]
  · rw [h, neg_neg, transportSign_eq_one_iff, orientationTransport_neg,
      (transportSign_eq_neg_one_iff hι).1 h]
    exact neg_neg o₁

/-- **Transport signs multiply under concatenation**, whatever the orientation at the middle
point. -/
theorem transportSign_trans (γ : Path b₀ b₁) (γ' : Path b₁ b₂) (o₀ : Orientation ℝ (E b₀) ι)
    (o₁ : Orientation ℝ (E b₁) ι) (o₂ : Orientation ℝ (E b₂) ι) :
    transportSign E hι (γ.trans γ') o₀ o₂ =
      transportSign E hι γ o₀ o₁ * transportSign E hι γ' o₁ o₂ := by
  have h : transportSign E hι (γ.trans γ') o₀ o₂ =
      transportSign E hι γ' (orientationTransport E hι γ o₀) o₂ := by
    rw [transportSign_def, transportSign_def, orientationTransport_trans, Equiv.trans_apply]
  rw [h]
  rcases Int.units_eq_one_or (transportSign E hι γ o₀ o₁) with h₁ | h₁
  · rw [h₁, one_mul, (transportSign_eq_one_iff hι).1 h₁]
  · rw [h₁, (transportSign_eq_neg_one_iff hι).1 h₁, transportSign_neg_left, neg_one_mul]

/-- **On an oriented bundle transport signs are trivial**: transport carries the orientation of the
bundle at the start of a path to the one at its end. -/
@[simp]
theorem _root_.TauCeti.VectorBundleOrientation.transportSign_eq_one
    (o : VectorBundleOrientation F E ι) (γ : Path b₀ b₁) :
    transportSign E hι γ (o b₀) (o b₁) = 1 :=
  (transportSign_eq_one_iff hι).2 (orientationTransport_eq_of_continuous hι (S := Set.univ)
    (fun b ↦ o b) ((o.continuous_mk_cover hι).comp continuous_subtypeVal) γ
    (fun _ ↦ Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _))

/-- **The transport sign on an oriented bundle** of an orientation `o` of the fibre at the start of
a path, for the orientation of the bundle at its end, compares `o` with the orientation of the
bundle at the start. -/
theorem _root_.TauCeti.VectorBundleOrientation.transportSign_eq_ite
    (oB : VectorBundleOrientation F E ι) (γ : Path b₀ b₁) (o : Orientation ℝ (E b₀) ι)
    [Decidable (o = oB b₀)] :
    transportSign E hι γ o (oB b₁) = if o = oB b₀ then 1 else -1 := by
  split_ifs with h
  · exact h ▸ oB.transportSign_eq_one hι γ
  · refine (Int.units_eq_one_or _).resolve_left fun h' ↦
      h ((orientationTransport E hι γ).injective ?_)
    rw [(transportSign_eq_one_iff hι).1 h',
      (transportSign_eq_one_iff hι).1 (oB.transportSign_eq_one hι γ)]

end Basic

section Character

universe uB uE uι

variable {B : Type uB} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type uE} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type uι} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F)

/-- **On loops the transport sign is the orientation character**, for either orientation of the
fibre over the base point. -/
theorem orientationCharacter_fromPath_eq_transportSign {b : B} (γ : Path b b)
    (o : Orientation ℝ (E b) ι) :
    orientationCharacter F E hι b (FundamentalGroup.fromPath (.mk γ)) =
      transportSign E hι γ o o := by
  rcases Int.units_eq_one_or (transportSign E hι γ o o) with h | h
  · rw [h, orientationCharacter_fromPath_eq_one_iff hι γ o, ← transportSign_eq_one_iff, h]
  · rw [h, orientationCharacter_fromPath_eq_neg_one_iff hι γ o, ← transportSign_eq_neg_one_iff, h]

variable (E) in
/-- The **trace sign** of a point `p` under a homotopy `K` from the identity of `B` to a map `θ`
with `θ p = b`, for orientations `op` of `E p` and `o` of `E b`: the transport sign of the trace of
`p` under `K`, a path from `p` to `b`. -/
def traceSign (hι : Fintype.card ι = finrank ℝ F) {θ : C(B, B)}
    (K : (ContinuousMap.id B).Homotopy θ) {p b : B} (hp : θ p = b) (op : Orientation ℝ (E p) ι)
    (o : Orientation ℝ (E b) ι) : ℤˣ :=
  transportSign E hι ((K.evalAt p).cast (ContinuousMap.id_apply p).symm hp.symm) op o

omit [FiniteDimensional ℝ F] in
/-- The defining formula of the trace sign. -/
theorem traceSign_def {θ : C(B, B)} (K : (ContinuousMap.id B).Homotopy θ) {p b : B} (hp : θ p = b)
    (op : Orientation ℝ (E p) ι) (o : Orientation ℝ (E b) ι) :
    traceSign E hι K hp op o =
      transportSign E hι ((K.evalAt p).cast (ContinuousMap.id_apply p).symm hp.symm) op o :=
  (rfl)

omit [FiniteDimensional ℝ F] in
/-- Reversing the orientation of the fibre over a point reverses its trace sign. -/
@[simp]
theorem traceSign_neg_left {θ : C(B, B)} (K : (ContinuousMap.id B).Homotopy θ) {p b : B}
    (hp : θ p = b) (op : Orientation ℝ (E p) ι) (o : Orientation ℝ (E b) ι) :
    traceSign E hι K hp (-op) o = -traceSign E hι K hp op o :=
  transportSign_neg_left hι _ op o

omit [FiniteDimensional ℝ F] in
/-- Reversing the orientation of the fibre over the base point reverses all trace signs. -/
@[simp]
theorem traceSign_neg_right {θ : C(B, B)} (K : (ContinuousMap.id B).Homotopy θ) {p b : B}
    (hp : θ p = b) (op : Orientation ℝ (E p) ι) (o : Orientation ℝ (E b) ι) :
    traceSign E hι K hp op (-o) = -traceSign E hι K hp op o :=
  transportSign_neg_right hι _ op o

omit [FiniteDimensional ℝ F] in
/-- **The trace sign on an oriented bundle** of an orientation `op` of the fibre over `p`, for the
orientation of the bundle at the base point, compares `op` with the orientation of the bundle at
`p`. -/
theorem _root_.TauCeti.VectorBundleOrientation.traceSign_eq_ite
    (oB : VectorBundleOrientation F E ι) {θ : C(B, B)} (K : (ContinuousMap.id B).Homotopy θ)
    {p b : B} (hp : θ p = b) (op : Orientation ℝ (E p) ι) [Decidable (op = oB p)] :
    traceSign E hι K hp op (oB b) = if op = oB p then 1 else -1 :=
  oB.transportSign_eq_ite hι _ op

/-- **The orientation character of the image of a path, from transport signs.** Let `K` be a
homotopy from the identity of `B` to `θ`, and `γ` a path from `p` to `q`, where `θ` sends `p` and
`q` to the same point `b`. For all orientations `op`, `oq` and `o` of the fibres over `p`, `q` and
`b`, the orientation character of the loop `θ ∘ γ` is the transport sign of `γ` for `op` and `oq`,
multiplied by the trace signs of `p` and `q` under `K`. -/
theorem orientationCharacter_fromPath_map_eq_mul {θ : C(B, B)}
    (K : (ContinuousMap.id B).Homotopy θ) {p q b : B} (hp : θ p = b) (hq : θ q = b)
    (γ : Path p q) (op : Orientation ℝ (E p) ι) (oq : Orientation ℝ (E q) ι)
    (o : Orientation ℝ (E b) ι) :
    orientationCharacter F E hι b (FundamentalGroup.fromPath
        (.mk ((γ.map θ.continuous).cast hp.symm hq.symm))) =
      traceSign E hι K hp op o * transportSign E hι γ op oq * traceSign E hι K hq oq o := by
  rw [traceSign_def, traceSign_def]
  -- Choose the orientations at `p` and `q` which the traces of these points transport to `o`; the
  -- given ones agree with them up to the transport signs of the traces.
  have key {x : B} (τ : Path x b) (ox : Orientation ℝ (E x) ι) :
      ∃ ox', orientationTransport E hι τ ox' = o ∧
        (transportSign E hι τ ox o = 1 ∧ ox = ox' ∨
          transportSign E hι τ ox o = -1 ∧ ox = -ox') := by
    obtain ⟨ox', h'⟩ := (orientationTransport E hι τ).surjective o
    refine ⟨ox', h', (Int.units_eq_one_or _).imp (fun h ↦ ⟨h, ?_⟩) fun h ↦ ⟨h, ?_⟩⟩
    · exact (orientationTransport E hι τ).injective
        (((transportSign_eq_one_iff hι).1 h).trans h'.symm)
    · refine (orientationTransport E hι τ).injective
        (((transportSign_eq_neg_one_iff hι).1 h).trans ?_)
      rw [orientationTransport_neg, h']
  obtain ⟨op', hop, hp'⟩ := key ((K.evalAt p).cast (ContinuousMap.id_apply p).symm hp.symm) op
  obtain ⟨oq', hoq, hq'⟩ := key ((K.evalAt q).cast (ContinuousMap.id_apply q).symm hq.symm) oq
  rw [orientationCharacter_fromPath_map_eq_ite hι K hp hq γ hop hoq, ← transportSign_def]
  rcases hp' with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hq' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> rw [h, h'] <;>
    simp

end Character

end VectorBundleOrientationCover

end TauCeti
