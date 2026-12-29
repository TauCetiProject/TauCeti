/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Sigma
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.String.Basic

/-!
# The tensor product of two finite strings

Over a Cartan datum with one simple root `α`, let `B(m)` and `B(n)` be the finite strings
(`TauCeti.KashiwaraCrystal.string`) with highest weights `μ` and `ν`. The tensor product
`B(m) ⊗ B(n)` is the direct sum of strings `B(m + n - 2k)`, one for each `k ≤ min(m, n)`. The
highest element of the `k`-th string is `b₀ ⊗ bₖ`, of weight `μ + ν - kα`, and its elements are

`b₀ ⊗ bₖ → b₁ ⊗ bₖ → ⋯ → b_(m-k) ⊗ bₖ → b_(m-k) ⊗ b_(k+1) → ⋯ → b_(m-k) ⊗ bₙ`.

For `n = 1` this is `B(m) ⊗ B(1) = B(m + 1) ⊔ B(m - 1)` for `m ≥ 1`, with highest elements
`b₀ ⊗ b₀` and `b₀ ⊗ b₁`.

## Main definitions

* `TauCeti.KashiwaraCrystal.stringTensorPair`: the `j`-th element of the `k`-th string.
* `TauCeti.KashiwaraCrystal.stringTensorHom`: the `k`-th string in `B(m) ⊗ B(n)`, as a morphism.
* `TauCeti.KashiwaraCrystal.stringTensorIso`: the strict isomorphism from the direct sum of the
  strings `B(m + n - 2k)` to `B(m) ⊗ B(n)`, with inverse given by
  `TauCeti.KashiwaraCrystal.stringTensorIso_symm_apply`.

## Main results

* `TauCeti.KashiwaraCrystal.isStrict_stringTensorHom`,
  `TauCeti.KashiwaraCrystal.isEmbedding_stringTensorHom`: the `k`-th string is strictly embedded.
* `TauCeti.KashiwaraCrystal.tensor_f_stringTensorPair`: the action of `f` along the `k`-th string.
* `TauCeti.KashiwaraCrystal.string_tensor_string_e_eq_none_iff`: the highest elements.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §4.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {m n k l : ℕ}

/-- The `j`-th element of the `k`-th string in `B(m) ⊗ B(n)`: it is `bⱼ ⊗ bₖ` for `j ≤ m - k` and
`b_(m-k) ⊗ b_(j+2k-m)` for `j ≥ m - k`. -/
def stringTensorPair (hm : k ≤ m) (hn : k ≤ n) (hl : l + 2 * k = m + n) (j : Fin (l + 1)) :
    Fin (m + 1) × Fin (n + 1) :=
  (⟨min j (m - k), by omega⟩, ⟨k + (j - (m - k)), by omega⟩)

@[simp]
theorem val_stringTensorPair_fst (hm : k ≤ m) (hn : k ≤ n) (hl : l + 2 * k = m + n)
    (j : Fin (l + 1)) : ((stringTensorPair hm hn hl j).1 : ℕ) = min (j : ℕ) (m - k) := (rfl)

@[simp]
theorem val_stringTensorPair_snd (hm : k ≤ m) (hn : k ≤ n) (hl : l + 2 * k = m + n)
    (j : Fin (l + 1)) : ((stringTensorPair hm hn hl j).2 : ℕ) = k + (j - (m - k)) := (rfl)

/-- The highest element of the `k`-th string is `b₀ ⊗ bₖ`. -/
@[simp]
theorem stringTensorPair_zero (hm : k ≤ m) (hn : k ≤ n) (hl : l + 2 * k = m + n) :
    stringTensorPair hm hn hl 0 = (0, ⟨k, by omega⟩) :=
  Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))

theorem stringTensorPair_injective (hm : k ≤ m) (hn : k ≤ n) (hl : l + 2 * k = m + n) :
    Function.Injective (stringTensorPair hm hn hl) := fun i j h => by
  have h1 := congrArg (fun x => (x.1 : ℕ)) h
  have h2 := congrArg (fun x => (x.2 : ℕ)) h
  simp only [val_stringTensorPair_fst, val_stringTensorPair_snd] at h1 h2
  exact Fin.ext (by omega)

/-- The element `bₐ ⊗ b_c` is in the string with `k = min(c, m - a)`, at the place `a + (c - k)`. -/
theorem stringTensorPair_min (x : Fin (m + 1) × Fin (n + 1)) :
    stringTensorPair (m := m) (n := n) (k := min (x.2 : ℕ) (m - x.1))
      (l := m + n - 2 * min (x.2 : ℕ) (m - x.1)) (by omega) (by omega) (by omega)
      ⟨x.1 + (x.2 - min (x.2 : ℕ) (m - x.1)), by omega⟩ = x := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · rw [val_stringTensorPair_fst]
    dsimp only
    omega
  · rw [val_stringTensorPair_snd]
    dsimp only
    omega

/-- **Every element of `B(m) ⊗ B(n)` is in exactly one of the strings, at exactly one place.** -/
theorem stringTensorPair_sigma_bijective :
    Function.Bijective fun x : Σ k : Fin (min m n + 1), Fin (m + n - 2 * k + 1) =>
      stringTensorPair (m := m) (n := n) (k := x.1) (by omega) (by omega) (by omega) x.2 := by
  refine ⟨?_, fun x => ⟨⟨⟨min (x.2 : ℕ) (m - x.1), by omega⟩, _⟩, stringTensorPair_min x⟩⟩
  rintro ⟨k, i⟩ ⟨k', j⟩ h
  have h1 := congrArg (fun x => (x.1 : ℕ)) h
  have h2 := congrArg (fun x => (x.2 : ℕ)) h
  simp only [val_stringTensorPair_fst, val_stringTensorPair_snd] at h1 h2
  obtain rfl : k = k' := Fin.ext (by omega)
  obtain rfl : i = j := Fin.ext (by omega)
  rfl

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Unique ι] (D : CartanDatum ι X Y)
  (μ ν : X) (hμ : D.pairing μ (D.coroot default) = m) (hν : D.pairing ν (D.coroot default) = n)

/-- The highest elements of `B(m) ⊗ B(n)` are the `b₀ ⊗ bₖ` with `k ≤ m`. -/
@[simp]
theorem string_tensor_string_e_eq_none_iff (i : ι) (x : Fin (m + 1) × Fin (n + 1)) :
    ((string D μ hμ).tensor (string D ν hν)).e i x = none ↔ x.1 = 0 ∧ (x.2 : ℕ) ≤ m := by
  rw [← Prod.mk.eta (p := x),
    tensor_e_eq_none_iff ((isSeminormal_string D μ hμ).zero_le_φ i x.1)
      ((isSeminormal_string D ν hν).e_eq_none_iff i x.2).1,
    string_e_eq_none_iff, string_ε, string_φ, WithBot.coe_le_coe]
  refine and_congr_right fun h => ?_
  simp [h]

/-- The operator `f` sends each element of the `k`-th string in `B(m) ⊗ B(n)`, except the last, to
the next one. -/
theorem tensor_f_stringTensorPair (hm : k ≤ m) (hn : k ≤ n) (hl : l + 2 * k = m + n) (i : ι)
    (j : Fin (l + 1)) (hj : (j : ℕ) < l) :
    ((string D μ hμ).tensor (string D ν hν)).f i (stringTensorPair hm hn hl j) =
      some (stringTensorPair hm hn hl ⟨j + 1, by omega⟩) := by
  rw [← Prod.mk.eta (p := stringTensorPair hm hn hl j)]
  -- `f` acts on the first factor as long as `j < m - k`, and then on the second.
  by_cases hjm : (j : ℕ) < m - k
  · rw [tensor_f_of_lt (by
        rw [string_ε, string_φ, WithBot.coe_lt_coe]
        simp only [val_stringTensorPair_fst, val_stringTensorPair_snd]
        omega),
      string_f_of_lt _ _ _ _ _ (by simp only [val_stringTensorPair_fst]; omega),
      Option.map_some, Option.some_inj]
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only [val_stringTensorPair_fst]
      omega
    · simp only [val_stringTensorPair_snd]
      omega
  · rw [tensor_f_of_le (by
        rw [string_ε, string_φ, WithBot.coe_le_coe]
        simp only [val_stringTensorPair_fst, val_stringTensorPair_snd]
        omega),
      string_f_of_lt _ _ _ _ _ (by simp only [val_stringTensorPair_snd]; omega),
      Option.map_some, Option.some_inj]
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only [val_stringTensorPair_fst]
      omega
    · simp only [val_stringTensorPair_snd]
      omega

/-- **The `k`-th string in `B(m) ⊗ B(n)`**, for `k ≤ min(m, n)`: a morphism from the string
`B(m + n - 2k)` with highest weight `μ + ν - kα`. -/
def stringTensorHom (hm : k ≤ m) (hn : k ≤ n) (hl : l + 2 * k = m + n) :
    Hom (string D (μ + ν - k • D.root default) (D.pairing_add_sub_nsmul_root_coroot_self hμ hν hl))
      ((string D μ hμ).tensor (string D ν hν)) where
  toFun j := some (stringTensorPair hm hn hl j)
  wt_of_toFun_eq_some {j y} h := by
    obtain rfl := Option.some_injective _ h
    have h1 : (stringTensorPair hm hn hl j).1.val + (stringTensorPair hm hn hl j).2.val =
        k + j := by
      simp only [val_stringTensorPair_fst, val_stringTensorPair_snd]
      omega
    have h2 := congrArg (· • D.root default) h1
    simp only [add_smul] at h2
    rw [tensor_wt, string_wt, string_wt, string_wt, sub_add_sub_comm, h2, sub_sub]
  ε_of_toFun_eq_some {i j y} h := by
    obtain rfl := Option.some_injective _ h
    rw [tensor_ε, string_ε, string_ε, string_ε, string_wt, Subsingleton.elim i default,
      D.pairing_sub_nsmul_root_coroot_self, hμ, ← WithBot.coe_add, ← WithBot.coe_max]
    refine congrArg _ ?_
    simp only [val_stringTensorPair_fst, val_stringTensorPair_snd]
    have := j.isLt
    omega
  f_of_toFun_eq_some {i j j' y y'} hf h h' := by
    obtain rfl := Option.some_injective _ h
    obtain rfl := Option.some_injective _ h'
    have hj : (j : ℕ) < l := by
      by_contra hj
      rw [(string_f_eq_none_iff _ _ _ i j).2 (Fin.ext (by simp; omega))] at hf
      simp at hf
    rw [string_f_of_lt _ _ _ _ _ hj, Option.some_inj] at hf
    subst hf
    exact tensor_f_stringTensorPair D μ ν hμ hν hm hn hl i j hj

@[simp]
theorem stringTensorHom_apply (hm : k ≤ m) (hn : k ≤ n) (hl : l + 2 * k = m + n)
    (j : Fin (l + 1)) :
    stringTensorHom D μ ν hμ hν hm hn hl j = some (stringTensorPair hm hn hl j) := (rfl)

/-- The inclusion of the `k`-th string commutes with the operators `e` and `f`. -/
theorem isStrict_stringTensorHom (hm : k ≤ m) (hn : k ≤ n) (hl : l + 2 * k = m + n) :
    (stringTensorHom D μ ν hμ hν hm hn hl).IsStrict :=
  Hom.isStrict_of_isSeminormal (isSeminormal_string _ _ _)
    ((isSeminormal_string D μ hμ).tensor (isSeminormal_string D ν hν)) _ fun j => by simp

/-- The `k`-th string is embedded in `B(m) ⊗ B(n)`. -/
theorem isEmbedding_stringTensorHom (hm : k ≤ m) (hn : k ≤ n) (hl : l + 2 * k = m + n) :
    (stringTensorHom D μ ν hμ hν hm hn hl).IsEmbedding :=
  Hom.isEmbedding_iff.2 ⟨fun _ => by simp,
    fun _ _ h => stringTensorPair_injective hm hn hl (by simpa using h)⟩

/-- **The tensor product of two finite strings**: `B(m) ⊗ B(n)` is the direct sum of the strings
`B(m + n - 2k)` with highest weights `μ + ν - kα`, for `k ≤ min(m, n)`. -/
noncomputable def stringTensorIso :
    StrictIso
      (sigma fun k : Fin (min m n + 1) => string D (μ + ν - (k : ℕ) • D.root default)
        (D.pairing_add_sub_nsmul_root_coroot_self (l := m + n - 2 * k) hμ hν (by omega)))
      ((string D μ hμ).tensor (string D ν hν)) :=
  .ofBijective
    (Hom.sigmaElim fun k => stringTensorHom D μ ν hμ hν (by omega) (by omega) (by omega))
    (Hom.IsStrict.sigmaElim fun _ => isStrict_stringTensorHom D μ ν hμ hν _ _ _) <| by
      convert (Equiv.ofBijective _ stringTensorPair_sigma_bijective).optionCongr.bijective
        using 1
      funext o
      cases o <;> simp

@[simp]
theorem stringTensorIso_apply (x : Σ k : Fin (min m n + 1), Fin (m + n - 2 * k + 1)) :
    stringTensorIso D μ ν hμ hν x =
      stringTensorPair (k := x.1) (by omega) (by omega) (by omega) x.2 :=
  Option.some_injective _ <| by
    rw [stringTensorIso, StrictIso.some_ofBijective_apply, Hom.sigmaElim_apply,
      stringTensorHom_apply]

/-- The element `bₐ ⊗ b_c` is in the string with `k = min(c, m - a)`, at the place `a + (c - k)`. -/
@[simp]
theorem stringTensorIso_symm_apply (x : Fin (m + 1) × Fin (n + 1)) :
    (stringTensorIso D μ ν hμ hν).symm x =
      ⟨⟨min (x.2 : ℕ) (m - x.1), by omega⟩,
        ⟨x.1 + (x.2 - min (x.2 : ℕ) (m - x.1)), by dsimp only; omega⟩⟩ :=
  EquivLike.injective (stringTensorIso D μ ν hμ hν) <| by
    rw [StrictIso.apply_symm_apply, stringTensorIso_apply]
    exact (stringTensorPair_min x).symm

/-! ### Checks -/

/-- In `B(m) ⊗ B(1)` the highest elements are `b₀ ⊗ b₀` and, for `m ≥ 1`, `b₀ ⊗ b₁`. -/
example (hν : D.pairing ν (D.coroot default) = (1 : ℕ)) (i : ι) (x : Fin (m + 1) × Fin 2) :
    ((string D μ hμ).tensor (string D ν hν)).e i x = none ↔
      x = (0, 0) ∨ 1 ≤ m ∧ x = (0, 1) := by
  rw [string_tensor_string_e_eq_none_iff]
  obtain ⟨a, c⟩ := x
  fin_cases c <;> simp [and_comm]

end KashiwaraCrystal

end TauCeti
