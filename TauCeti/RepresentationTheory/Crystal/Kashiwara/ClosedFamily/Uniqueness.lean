/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.ClosedFamily.Basic

/-!
# Joseph's uniqueness theorem for closed families of crystals

Let `D` be a Cartan datum with finite index set. Joseph's theorem
(`TauCeti.KashiwaraCrystal.IsClosedFamily.existsUnique_strictIso`) says that there is at most one
closed family of crystals over `D` (`TauCeti.KashiwaraCrystal.IsClosedFamily`): if `(B_λ, b_λ)` and
`(B'_λ, b'_λ)` are closed, then for each dominant `λ` there is exactly one strict isomorphism
`B_λ ≅ B'_λ` with `b_λ ↦ b'_λ`.

## The proof

Joseph passes to the limit crystal `B(∞)` of the family. We argue directly with lowering words
`f_w`. The claim is that `f_v b_λ = f_w b_λ` implies `f_v b'_λ = f_w b'_λ`, for all `λ`, by
induction on the common length `n + 1` of `v` and `w`; up to length `n` the two families then have
the same string functions. Write `x = f_v b_λ = f_w b_λ`. If the last letters `i`, `j` of `v`, `w`
agree, induction applies to the shorter words. Otherwise one of them, say `i`, differs from the
first letter `k` of `v`. Choose `μ ∈ X⁺` with `⟨μ, hₖ⟩ = 0` and `⟨μ, hᵢ⟩ ≥ n + 1`. Closedness, used
for `λ + μ` and for `μ + λ`, moves the relation from `b_λ` to `b_λ ⊗ b_μ` and on to `b_μ ⊗ b_λ`,
where `f_v (b_μ ⊗ b_λ) = f_w (b_μ ⊗ b_λ) = p ⊗ q`. Here `q ≠ b_λ` because the first letter `k` acts
on `b_λ`, and `p ≠ b_μ` because `eᵢ` does not kill `p ⊗ q` although `εᵢ q ≤ n + 1 ≤ φᵢ b_μ`. So `p`
and `q` both have depth at most `n`, induction carries them to the second family, and closedness of
the second family leads back to `b'_λ`.

## Main definitions

* `TauCeti.KashiwaraCrystal.IsClosedFamily.strictIso`: the isomorphism `B_λ ≅ B'_λ`.

## Main results

* `TauCeti.KashiwaraCrystal.IsClosedFamily.fWord_eq_fWord_iff`: in two closed families the same
  lowering words carry the distinguished elements to equal elements.
* `TauCeti.KashiwaraCrystal.IsClosedFamily.existsUnique_strictIso`: Joseph's uniqueness theorem.

## References

* A. Joseph, *Quantum groups and their primitive ideals*, Ergebnisse der Mathematik (3) 29,
  Springer, 1995, §6.4.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}

namespace IsClosedFamily

variable {B B' : D.dominantWeights → Type*} {c : ∀ lam, KashiwaraCrystal D (B lam)}
  {b : ∀ lam, B lam} {c' : ∀ lam, KashiwaraCrystal D (B' lam)} {b' : ∀ lam, B' lam}

/-! ### Comparison of two closed families -/

/-- The inductive statement of the uniqueness theorem: lowering words of length at most `n` defined
on `b_λ` are defined on `b'_λ`, and words agreeing with them on `b_λ` agree with them on `b'_λ`. -/
private def Transfers (c : ∀ lam, KashiwaraCrystal D (B lam)) (b : ∀ lam, B lam)
    (c' : ∀ lam, KashiwaraCrystal D (B' lam)) (b' : ∀ lam, B' lam) (n : ℕ) : Prop :=
  ∀ (lam : D.dominantWeights) (w : List ι) (x : B lam), w.length ≤ n →
    (c lam).fWord w (b lam) = some x → ∃ x', (c' lam).fWord w (b' lam) = some x' ∧
      ∀ v, (c lam).fWord v (b lam) = some x → (c' lam).fWord v (b' lam) = some x'

section Two

variable (hc : IsClosedFamily c b) (hc' : IsClosedFamily c' b') {n : ℕ}
include hc hc'

/-- Where words transfer, `εᵢ` does not decrease. -/
private theorem ε_le_of_transfers (h : Transfers c b c' b' n) {lam : D.dominantWeights}
    {w : List ι} {x : B lam} {x' : B' lam} (hw : w.length ≤ n)
    (hx : (c lam).fWord w (b lam) = some x) (hx' : (c' lam).fWord w (b' lam) = some x') (i : ι) :
    (c lam).ε i x ≤ (c' lam).ε i x' := by
  obtain ⟨a, m, hm, ha⟩ := hc.exists_fWord_append_replicate lam i x
  obtain ⟨y, hy, hv⟩ := h lam w x hw hx
  obtain rfl : y = x' := Option.some_injective _ (hy.symm.trans hx')
  have := hv _ ha
  rw [fWord_append, Option.bind_eq_some_iff] at this
  obtain ⟨z, -, hz⟩ := this
  rw [hm]
  exact (hc'.isSeminormal lam).le_ε_of_fWord_replicate_eq_some hz

/-- Where words transfer both ways, the string functions `εᵢ` agree. -/
private theorem ε_eq_of_transfers (h : Transfers c b c' b' n)
    (h' : Transfers c' b' c b n)
    {lam : D.dominantWeights} {w : List ι} {x : B lam} {x' : B' lam}
    (hw : w.length ≤ n) (hx : (c lam).fWord w (b lam) = some x)
    (hx' : (c' lam).fWord w (b' lam) = some x') (i : ι) : (c' lam).ε i x' = (c lam).ε i x :=
  (ε_le_of_transfers hc' hc h' hw hx' hx i).antisymm (ε_le_of_transfers hc hc' h hw hx hx' i)

/-- Where words transfer both ways, the string functions `φᵢ` agree. -/
private theorem φ_eq_of_transfers (h : Transfers c b c' b' n)
    (h' : Transfers c' b' c b n)
    {lam : D.dominantWeights} {w : List ι} {x : B lam} {x' : B' lam}
    (hw : w.length ≤ n) (hx : (c lam).fWord w (b lam) = some x)
    (hx' : (c' lam).fWord w (b' lam) = some x') (i : ι) : (c' lam).φ i x' = (c lam).φ i x := by
  rw [φ_eq_ε_add, φ_eq_ε_add, ε_eq_of_transfers hc hc' h h' hw hx hx', wt_of_fWord_eq_some hx,
    wt_of_fWord_eq_some hx', hc.wt_apply, hc'.wt_apply]

/-- Where words transfer both ways, one more lowering operator transfers. -/
private theorem exists_f_eq_some (h : Transfers c b c' b' n)
    (h' : Transfers c' b' c b n)
    {lam : D.dominantWeights} {w : List ι} {x y : B lam} {x' : B' lam}
    (hw : w.length ≤ n) (hx : (c lam).fWord w (b lam) = some x)
    (hx' : (c' lam).fWord w (b' lam) = some x') {i : ι} (hy : (c lam).f i x = some y) :
    ∃ y', (c' lam).f i x' = some y' := by
  refine Option.ne_none_iff_exists'.1 fun h0 => ?_
  rw [(hc'.isSeminormal lam).f_eq_none_iff, φ_eq_of_transfers hc hc' h h' hw hx hx',
    ← (hc.isSeminormal lam).f_eq_none_iff, hy] at h0
  exact Option.some_ne_none _ h0

/-- Where words transfer both ways up to length `n`, a lowering word of length at most `n + 1` on
`b_μ ⊗ b_λ` splits into words on the two factors in the same way in both families. -/
private theorem exists_fWord_tensor (h : Transfers c b c' b' n)
    (h' : Transfers c' b' c b n)
    {lam mu : D.dominantWeights} {w : List ι}
    (hw : w.length ≤ n + 1) {p : B mu} {q : B lam}
    (hpq : ((c mu).tensor (c lam)).fWord w (b mu, b lam) = some (p, q)) :
    ∃ (u v : List ι) (p' : B' mu) (q' : B' lam), u.length + v.length = w.length ∧
      (c mu).fWord u (b mu) = some p ∧ (c' mu).fWord u (b' mu) = some p' ∧
      (c lam).fWord v (b lam) = some q ∧ (c' lam).fWord v (b' lam) = some q' ∧
      ((c' mu).tensor (c' lam)).fWord w (b' mu, b' lam) = some (p', q') := by
  induction w using List.reverseRecOn generalizing p q with
  | nil =>
    obtain ⟨rfl, rfl⟩ : b mu = p ∧ b lam = q := by simpa using hpq
    exact ⟨[], [], b' mu, b' lam, by simp⟩
  | append_singleton w i ih =>
    rw [List.length_append, List.length_singleton] at hw
    rw [fWord_append, Option.bind_eq_some_iff] at hpq
    obtain ⟨⟨p₀, q₀⟩, h₀, hpq⟩ := hpq
    obtain ⟨u, v, p', q', hlen, hp, hp', hq, hq', hpq'⟩ := ih (by omega) h₀
    have hε := ε_eq_of_transfers hc hc' h h' (w := v) (by omega) hq hq' i
    have hφ := φ_eq_of_transfers hc hc' h h' (w := u) (by omega) hp hp' i
    rw [fWord_singleton] at hpq
    by_cases hlt : (c lam).ε i q₀ < (c mu).φ i p₀
    · rw [tensor_f_of_lt hlt, Option.map_eq_some_iff] at hpq
      obtain ⟨p₁, hp₁, heq⟩ := hpq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨p₁', hp₁'⟩ := exists_f_eq_some hc hc' h h' (w := u) (by omega) hp hp' hp₁
      refine ⟨u ++ [i], v, p₁', q', by simp; omega, ?_, ?_, hq, hq', ?_⟩
      · rw [fWord_append, hp, Option.bind_some, fWord_singleton, hp₁]
      · rw [fWord_append, hp', Option.bind_some, fWord_singleton, hp₁']
      · rw [fWord_append, hpq', Option.bind_some, fWord_singleton,
          tensor_f_of_lt (by rwa [hε, hφ]), hp₁', Option.map_some]
    · rw [tensor_f_of_le (not_lt.1 hlt), Option.map_eq_some_iff] at hpq
      obtain ⟨q₁, hq₁, heq⟩ := hpq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨q₁', hq₁'⟩ := exists_f_eq_some hc hc' h h' (w := v) (by omega) hq hq' hq₁
      refine ⟨u, v ++ [i], p', q₁', by simp; omega, hp, hp', ?_, ?_, ?_⟩
      · rw [fWord_append, hq, Option.bind_some, fWord_singleton, hq₁]
      · rw [fWord_append, hq', Option.bind_some, fWord_singleton, hq₁']
      · rw [fWord_append, hpq', Option.bind_some, fWord_singleton,
          tensor_f_of_le (by rw [hε, hφ]; exact not_lt.1 hlt), hq₁', Option.map_some]

end Two

section Step

variable (hc : IsClosedFamily c b)
include hc

/-- If a word starting with `k` is defined on `b_μ ⊗ b_λ`, with value `p ⊗ q`, and
`⟨μ, hₖ⟩ = 0`, then `q ≠ b_λ`. -/
private theorem snd_ne_of_coweight_eq_zero {lam mu : D.dominantWeights} {k : ι} {w : List ι}
    {p : B mu} {q : B lam} (hk : D.coweight (mu : X) k = 0)
    (h : ((c mu).tensor (c lam)).fWord (k :: w) (b mu, b lam) = some (p, q)) : q ≠ b lam := by
  rintro rfl
  rw [fWord_cons, tensor_f_of_le (by rw [hc.φ_eq_coweight, hc.ε_eq_zero, hk]; rfl),
    Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, h⟩ := h
  obtain ⟨q₁, hq₁, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨-, v, -, hv⟩ := exists_fWord_eq_some_of_fWord_tensor_eq_some h
  have : (c lam).fWord (k :: v) (b lam) = some (b lam) := by
    rw [fWord_cons, hq₁, Option.bind_some, hv]
  simpa using length_eq_of_fWord_eq_some this ((c lam).fWord_nil _)

/-- If `eᵢ` does not kill `p ⊗ q` and `εᵢ q ≤ ⟨μ, hᵢ⟩`, then `p ≠ b_μ`. -/
private theorem fst_ne_of_le_coweight {lam mu : D.dominantWeights} {i : ι} {p : B mu} {q : B lam}
    (hq : (c lam).ε i q ≤ (D.coweight (mu : X) i : WithBot ℤ))
    (h : ((c mu).tensor (c lam)).e i (p, q) ≠ none) : p ≠ b mu := by
  rintro rfl
  rw [tensor_e_of_le (by rwa [hc.φ_eq_coweight]), hc.e_eq_none] at h
  exact h rfl

end Step

section Induction

variable (hc : IsClosedFamily c b) (hc' : IsClosedFamily c' b') {n : ℕ}
include hc hc'

/-- The last step of a word of length `n + 1` defined on `b_λ`, in both families. -/
private theorem exists_last_step (h : Transfers c b c' b' n)
    (h' : Transfers c' b' c b n)
    {lam : D.dominantWeights} {v : List ι} {x : B lam}
    (hv : v.length = n + 1) (hx : (c lam).fWord v (b lam) = some x) :
    ∃ (v₀ : List ι) (i : ι) (y : B lam) (y' x' : B' lam), v = v₀ ++ [i] ∧ v₀.length ≤ n ∧
      (c lam).fWord v₀ (b lam) = some y ∧ (c' lam).fWord v₀ (b' lam) = some y' ∧
      (c lam).f i y = some x ∧ (c' lam).f i y' = some x' ∧
      (c' lam).fWord v (b' lam) = some x' := by
  obtain ⟨v₀, i, rfl⟩ := (List.eq_nil_or_concat' v).resolve_left (by rintro rfl; simp at hv)
  rw [List.length_append, List.length_singleton] at hv
  rw [fWord_append, Option.bind_eq_some_iff] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rw [fWord_singleton] at hyx
  obtain ⟨y', hy', -⟩ := h lam v₀ y (by omega) hy
  obtain ⟨x', hx'⟩ := exists_f_eq_some hc hc' h h' (w := v₀) (by omega) hy hy' hyx
  exact ⟨v₀, i, y, y', x', rfl, by omega, hy, hy', hyx, hx',
    by rw [fWord_append, hy', Option.bind_some, fWord_singleton, hx']⟩

/-- Two words of length `n + 1` that agree on `b_μ ⊗ b_λ`, with a value `p ⊗ q` for which
`p ≠ b_μ` and `q ≠ b_λ`, agree on `b'_μ ⊗ b'_λ`: both factors have depth at most `n`. -/
private theorem fWord_tensor_eq_of_ne (h : Transfers c b c' b' n)
    (h' : Transfers c' b' c b n)
    {lam mu : D.dominantWeights} {v w : List ι}
    (hv : v.length = n + 1) (hw : w.length = n + 1) {p : B mu} {q : B lam}
    (hpv : ((c mu).tensor (c lam)).fWord v (b mu, b lam) = some (p, q))
    (hpw : ((c mu).tensor (c lam)).fWord w (b mu, b lam) = some (p, q))
    (hp : p ≠ b mu) (hq : q ≠ b lam) :
    ((c' mu).tensor (c' lam)).fWord v (b' mu, b' lam) =
      ((c' mu).tensor (c' lam)).fWord w (b' mu, b' lam) := by
  obtain ⟨u₁, v₁, p₁, q₁, hlen₁, hp₁, hp₁', hq₁, hq₁', hpq₁⟩ :=
    exists_fWord_tensor hc hc' h h' hv.le hpv
  obtain ⟨u₂, v₂, p₂, q₂, -, hp₂, hp₂', hq₂, hq₂', hpq₂⟩ :=
    exists_fWord_tensor hc hc' h h' hw.le hpw
  have hu₁ := List.length_pos_iff.2 (show u₁ ≠ [] by rintro rfl; exact hp (by simpa using hp₁.symm))
  have hv₁ := List.length_pos_iff.2 (show v₁ ≠ [] by rintro rfl; exact hq (by simpa using hq₁.symm))
  obtain ⟨p₃, hp₃, hpv⟩ := h mu u₁ p (by omega) hp₁
  obtain ⟨q₃, hq₃, hqv⟩ := h lam v₁ q (by omega) hq₁
  obtain rfl : p₂ = p₁ := Option.some_injective _
    ((hp₂'.symm.trans (hpv u₂ hp₂)).trans (hp₃.symm.trans hp₁'))
  obtain rfl : q₂ = q₁ := Option.some_injective _
    ((hq₂'.symm.trans (hqv v₂ hq₂)).trans (hq₃.symm.trans hq₁'))
  exact hpq₁.trans hpq₂.symm

/-- The main case of the inductive step: words of length `n + 1` with different last letters. -/
private theorem fWord_eq_of_ne_last [Finite ι] (h : Transfers c b c' b' n)
    (h' : Transfers c' b' c b n)
    {lam : D.dominantWeights}
    {v₀ w₀ : List ι} {i j : ι} (hij : i ≠ j) (hw : (w₀ ++ [i]).length = n + 1)
    (hv : (v₀ ++ [j]).length = n + 1) {x : B lam} {x' x'' : B' lam}
    (hx : (c lam).fWord (w₀ ++ [i]) (b lam) = some x)
    (hvx : (c lam).fWord (v₀ ++ [j]) (b lam) = some x)
    (hx' : (c' lam).fWord (w₀ ++ [i]) (b' lam) = some x')
    (hvx' : (c' lam).fWord (v₀ ++ [j]) (b' lam) = some x'') : x'' = x' := by
  -- One of the last letters differs from the first letter `k` of `w₀ ++ [i]`.
  obtain ⟨k, w₁, hk⟩ := List.exists_cons_of_length_eq_add_one hw
  obtain ⟨l, hkl, hl⟩ : ∃ l, k ≠ l ∧ (l = i ∨ l = j) := by
    rcases eq_or_ne k i with rfl | hki
    · exact ⟨j, hij, .inr rfl⟩
    · exact ⟨i, hki, .inl rfl⟩
  obtain ⟨mu, hmu, hmul, hmu0⟩ := D.exists_mem_dominantWeights_le_coweight l (n + 1)
  lift mu to D.dominantWeights using hmu
  -- Move to `b_μ ⊗ b_λ`.
  obtain ⟨⟨p, q⟩, hpw⟩ := Option.isSome_iff_exists.1 <|
    (hc.isSome_fWord_tensor_comm lam mu _).1 (by
      rw [hc.fWord_tensor_of_fWord_eq_some hx, Option.isSome_some])
  have hpv := ((hc.fWord_tensor_eq_comm lam mu _ _).1
    ((hc.fWord_tensor_of_fWord_eq_some hvx).trans
      (hc.fWord_tensor_of_fWord_eq_some hx).symm)).trans hpw
  have hq : q ≠ b lam := hc.snd_ne_of_coweight_eq_zero (hmu0 k hkl) (hk ▸ hpw)
  have hp : p ≠ b mu := by
    obtain ⟨_, a, _, _, hlen, -, -, ha, -⟩ := exists_fWord_tensor hc hc' h h' hw.le hpw
    refine hc.fst_ne_of_le_coweight (i := l) ((hc.ε_le_length ha l).trans
      (WithBot.coe_le_coe.2 (le_trans (Int.ofNat_le.2 (by omega)) hmul))) ?_
    have key {u₀ : List ι}
        (hu : ((c mu).tensor (c lam)).fWord (u₀ ++ [l]) (b mu, b lam) = some (p, q)) :
        ((c mu).tensor (c lam)).e l (p, q) ≠ none := by
      rw [fWord_append, Option.bind_eq_some_iff] at hu
      obtain ⟨r, -, hr⟩ := hu
      rw [fWord_singleton, f_eq_some_iff] at hr
      simp [hr]
    rcases hl with rfl | rfl
    · exact key hpw
    · exact key hpv
  -- Transfer to the second family, and return to `b'_λ`.
  have hT := (hc'.fWord_tensor_eq_comm lam mu _ _).2
    (fWord_tensor_eq_of_ne hc hc' h h' hv hw hpv hpw hp hq)
  rw [hc'.fWord_tensor_of_fWord_eq_some hvx', hc'.fWord_tensor_of_fWord_eq_some hx'] at hT
  exact (Prod.mk.inj (Option.some_injective _ hT)).1

/-- The inductive step of the uniqueness theorem. -/
private theorem transfers_succ [Finite ι] (h : Transfers c b c' b' n)
    (h' : Transfers c' b' c b n) :
    Transfers c b c' b' (n + 1) := by
  intro lam w x hw hx
  rcases hw.lt_or_eq with hw | hw
  · exact h lam w x (by omega) hx
  obtain ⟨w₀, i, y, y', x', rfl, hlw, hy, hy', hyx, hx', hwx'⟩ :=
    exists_last_step hc hc' h h' hw hx
  refine ⟨x', hwx', fun v hv => ?_⟩
  have hvlen := (length_eq_of_fWord_eq_some hv hx).trans hw
  obtain ⟨v₀, j, z, z', x'', rfl, -, hz, hz', hzx, hx'', hvx'⟩ :=
    exists_last_step hc hc' h h' hvlen hv
  rw [hvx']
  rcases eq_or_ne i j with rfl | hij
  · -- The last letters agree: `y = z`, and induction applies to the shorter words.
    obtain rfl : y = z := Option.some_injective _
      (((c lam).f_eq_some_iff.1 hyx).symm.trans ((c lam).f_eq_some_iff.1 hzx))
    obtain ⟨y'', hy'', hyv⟩ := h lam w₀ y hlw hy
    obtain rfl : y'' = y' := Option.some_injective _ (hy''.symm.trans hy')
    obtain rfl : y'' = z' := Option.some_injective _ ((hyv v₀ hz).symm.trans hz')
    rw [← hx'', hx']
  · rw [fWord_eq_of_ne_last hc hc' h h' hij hw hvlen hx hv hwx' hvx']

end Induction

/-- The empty word transfers. -/
private theorem transfers_zero : Transfers c b c' b' 0 := by
  intro lam w x hw hx
  obtain rfl : w = [] := List.length_eq_zero_iff.1 (by omega)
  refine ⟨b' lam, by simp, fun v hv => ?_⟩
  obtain rfl : v = [] := List.length_eq_zero_iff.1 (length_eq_of_fWord_eq_some hv hx)
  simp

private theorem transfers [Finite ι] (hc : IsClosedFamily c b)
    (hc' : IsClosedFamily c' b') (n : ℕ) : Transfers c b c' b' n ∧ Transfers c' b' c b n := by
  induction n with
  | zero => exact ⟨transfers_zero, transfers_zero⟩
  | succ n ih => exact ⟨transfers_succ hc hc' ih.1 ih.2, transfers_succ hc' hc ih.2 ih.1⟩

/-! ### Joseph's uniqueness theorem -/

section Unique

variable [Finite ι] (hc : IsClosedFamily c b) (hc' : IsClosedFamily c' b')
include hc hc'

/-- In two closed families, a lowering word is defined on `b_λ` exactly when it is defined on
`b'_λ`. -/
theorem isSome_fWord_iff (lam : D.dominantWeights) (w : List ι) :
    ((c lam).fWord w (b lam)).isSome ↔ ((c' lam).fWord w (b' lam)).isSome := by
  simp only [Option.isSome_iff_exists]
  constructor <;> rintro ⟨x, hx⟩
  · exact ((transfers hc hc' w.length).1 lam w x le_rfl hx).imp fun _ h => h.1
  · exact ((transfers hc hc' w.length).2 lam w x le_rfl hx).imp fun _ h => h.1

/-- In two closed families, two lowering words that agree on `b_λ` agree on `b'_λ`. -/
private theorem fWord_eq_fWord {lam : D.dominantWeights} {v w : List ι}
    (h : (c lam).fWord v (b lam) = (c lam).fWord w (b lam)) :
    (c' lam).fWord v (b' lam) = (c' lam).fWord w (b' lam) := by
  cases hx : (c lam).fWord w (b lam) with
  | none =>
    have hv := hc.isSome_fWord_iff hc' lam v
    have hw := hc.isSome_fWord_iff hc' lam w
    simp_all
  | some x =>
    obtain ⟨x', hx', hv⟩ := (transfers hc hc' w.length).1 lam w x le_rfl hx
    rw [hx', hv v (h.trans hx)]

/-- In two closed families, two lowering words agree on `b_λ` exactly when they agree on `b'_λ`. -/
theorem fWord_eq_fWord_iff (lam : D.dominantWeights) (v w : List ι) :
    (c lam).fWord v (b lam) = (c lam).fWord w (b lam) ↔
      (c' lam).fWord v (b' lam) = (c' lam).fWord w (b' lam) :=
  ⟨hc.fWord_eq_fWord hc', hc'.fWord_eq_fWord hc⟩

/-- In two closed families there is a map `B_λ → B'_λ` with `f_w b_λ ↦ f_w b'_λ` for every
word `w`. -/
private theorem exists_map_fWord (lam : D.dominantWeights) :
    ∃ g : B lam → B' lam, ∀ (w : List ι) (x : B lam),
      (c lam).fWord w (b lam) = some x → (c' lam).fWord w (b' lam) = some (g x) := by
  choose W hW using hc.exists_fWord_eq_some lam
  choose g hg using fun x => Option.isSome_iff_exists.1
    ((hc.isSome_fWord_iff hc' lam (W x)).1 (by simp [hW x]))
  exact ⟨g, fun w x h => by rw [← hg x, ← hc.fWord_eq_fWord_iff hc', h, hW]⟩

omit [Finite ι] hc' in
/-- A map with `f_w b_λ ↦ f_w b'_λ` commutes with the lowering operators where they are defined. -/
private theorem f_map_eq_some {lam : D.dominantWeights} {g : B lam → B' lam}
    (hg : ∀ (w : List ι) (x : B lam),
      (c lam).fWord w (b lam) = some x → (c' lam).fWord w (b' lam) = some (g x))
    {i : ι} {x y : B lam} (h : (c lam).f i x = some y) : (c' lam).f i (g x) = some (g y) := by
  obtain ⟨w, hw⟩ := hc.exists_fWord_eq_some lam x
  have := hg (w ++ [i]) y (by rw [fWord_append, hw, Option.bind_some, fWord_singleton, h])
  rwa [fWord_append, hg w x hw, Option.bind_some, fWord_singleton] at this

/-- **Joseph's uniqueness theorem**: two closed families of crystals `(B_λ, b_λ)` and
`(B'_λ, b'_λ)` are isomorphic. For every dominant `λ` there is exactly one strict isomorphism
`B_λ ≅ B'_λ` carrying `b_λ` to `b'_λ`. -/
theorem existsUnique_strictIso (lam : D.dominantWeights) :
    ∃! ψ : StrictIso (c lam) (c' lam), ψ (b lam) = b' lam := by
  obtain ⟨g, hg⟩ := hc.exists_map_fWord hc' lam
  obtain ⟨g', hg'⟩ := hc'.exists_map_fWord hc lam
  have hleft (x : B lam) : g' (g x) = x := by
    obtain ⟨w, hw⟩ := hc.exists_fWord_eq_some lam x
    exact Option.some_injective _ ((hg' w _ (hg w x hw)).symm.trans hw)
  have hright (x : B' lam) : g (g' x) = x := by
    obtain ⟨w, hw⟩ := hc'.exists_fWord_eq_some lam x
    exact Option.some_injective _ ((hg w _ (hg' w x hw)).symm.trans hw)
  have hε (i : ι) (x : B lam) : (c' lam).ε i (g x) = (c lam).ε i x := by
    obtain ⟨w, hw⟩ := hc.exists_fWord_eq_some lam x
    have h := transfers hc hc' w.length
    exact ε_eq_of_transfers hc hc' h.1 h.2 le_rfl hw (hg w x hw) i
  have hwt (x : B lam) : (c' lam).wt (g x) = (c lam).wt x := by
    obtain ⟨w, hw⟩ := hc.exists_fWord_eq_some lam x
    rw [wt_of_fWord_eq_some hw, wt_of_fWord_eq_some (hg w x hw), hc.wt_apply, hc'.wt_apply]
  have he (i : ι) (x : B lam) : (c' lam).e i (g x) = ((c lam).e i x).map g := by
    ext y
    rw [Option.map_eq_some_iff, e_eq_some_iff]
    constructor
    · exact fun h => ⟨g' y, by rw [e_eq_some_iff, hc'.f_map_eq_some hg' h, hleft], hright y⟩
    · rintro ⟨z, hz, rfl⟩
      exact hc.f_map_eq_some hg ((c lam).e_eq_some_iff.1 hz)
  refine ⟨⟨⟨g, g', hleft, hright⟩, hwt, hε, he⟩, ?_, fun χ hχ => StrictIso.ext fun x => ?_⟩
  · have h := hg [] (b lam) (by simp)
    rw [fWord_nil] at h
    exact (Option.some_injective _ h).symm
  · obtain ⟨w, hw⟩ := hc.exists_fWord_eq_some lam x
    refine Option.some_injective _ (Eq.trans ?_ (hg w x hw))
    rw [← hχ, χ.fWord_apply, hw, Option.map_some]

/-- The strict isomorphism of **Joseph's uniqueness theorem** between the members of weight `λ` of
two closed families. -/
noncomputable def strictIso (lam : D.dominantWeights) : StrictIso (c lam) (c' lam) :=
  (hc.existsUnique_strictIso hc' lam).choose

@[simp]
theorem strictIso_apply (lam : D.dominantWeights) : hc.strictIso hc' lam (b lam) = b' lam :=
  (hc.existsUnique_strictIso hc' lam).choose_spec.1

/-- The isomorphism between two closed families is determined by the distinguished elements. -/
theorem eq_strictIso {lam : D.dominantWeights} {ψ : StrictIso (c lam) (c' lam)}
    (hψ : ψ (b lam) = b' lam) : ψ = hc.strictIso hc' lam :=
  (hc.existsUnique_strictIso hc' lam).choose_spec.2 ψ hψ

end Unique

end IsClosedFamily

end KashiwaraCrystal

end TauCeti
