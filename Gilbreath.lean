import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace GilbreathResearch

/-- Один шаг треугольника Гильбрайта: модули разностей соседних элементов -/
def step : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | x :: y :: xs => Int.natAbs ((y : ℤ) - (x : ℤ)) :: step (y :: xs)

/-- Вспомогательный предикат: все элементы списка принадлежат {0, 2} -/
def AllZeroOrTwo (l : List ℕ) : Prop :=
  ∀ x ∈ l, x = 0 ∨ x = 2

/-- Вспомогательный предикат: все элементы списка принадлежат {0, 2, 4} -/
def AllZeroTwoOrFour (l : List ℕ) : Prop :=
  ∀ x ∈ l, x = 0 ∨ x = 2 ∨ x = 4

/-! ### 1. Теорема о поглощающем инварианте {1, 0, 2} -/

lemma step_allZeroOrTwo {l : List ℕ} (h : AllZeroOrTwo l) : AllZeroOrTwo (step l) := by
  induction l with
  | nil => simp [step, AllZeroOrTwo]
  | cons x xs ih =>
    cases xs with
    | nil => simp [step, AllZeroOrTwo]
    | cons y ys =>
      intro z hz
      simp only [step, List.mem_cons] at hz
      rcases hz with rfl | hz_tail
      · have hx : x = 0 ∨ x = 2 := h x (by simp)
        have hy : y = 0 ∨ y = 2 := h y (by simp)
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
      · exact ih (fun w hw => h w (by simp [hw])) z hz_tail

theorem gilbreath_invariant_102 {a : ℕ} {xs : List ℕ}
    (ha : a = 0 ∨ a = 2) (hxs : AllZeroOrTwo xs) :
    ∃ b : ℕ, ∃ ys : List ℕ,
      step (1 :: a :: xs) = 1 :: b :: ys ∧ (b = 0 ∨ b = 2) ∧ AllZeroOrTwo ys := by
  cases xs with
  | nil =>
    rcases ha with rfl | rfl
    · exact ⟨0, [], by simp [step], Or.inl rfl, by simp [AllZeroOrTwo]⟩
    · exact ⟨2, [], by simp [step], Or.inr rfl, by simp [AllZeroOrTwo]⟩
  | cons y ys =>
    have hy : y = 0 ∨ y = 2 := hxs y (by simp)
    have h_step_tail : AllZeroOrTwo (step (a :: y :: ys)) := by
      apply step_allZeroOrTwo
      intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact ha
      · exact hxs w hw'
    have h_head : Int.natAbs ((a : ℤ) - 1) = 1 := by
      rcases ha with rfl | rfl <;> decide
    have h_second : Int.natAbs ((y : ℤ) - (a : ℤ)) = 0 ∨ Int.natAbs ((y : ℤ) - (a : ℤ)) = 2 := by
      rcases ha with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
    refine ⟨Int.natAbs ((y : ℤ) - (a : ℤ)), step (y :: ys), ?_, h_second, ?_⟩
    · simp [step, h_head]
    · intro w hw
      exact h_step_tail w (by simp [step, hw])

/-! ### 2. Лемма о двухшаговом сжатии алфавита {0, 2, 4} -/

theorem two_step_compression_024 {a₂ a₃ : ℕ} {xs : List ℕ}
    (ha₂ : a₂ = 0 ∨ a₂ = 2 ∨ a₂ = 4) (ha₃ : a₃ = 0 ∨ a₃ = 2 ∨ a₃ = 4) :
    (step (step (1 :: a₂ :: a₃ :: xs))).head? = some 3 ↔ a₂ = 4 ∧ a₃ = 4 := by
  simp only [step, List.head?_cons, Option.some.injEq]
  rcases ha₂ with rfl | rfl | rfl <;> rcases ha₃ with rfl | rfl | rfl <;> decide

/-! ### 3. Тождество L1-диссипации для неотрицательных целых чисел -/

theorem abs_sub_eq_add_sub_two_min (x y : ℕ) :
    Int.natAbs ((x : ℤ) - (y : ℤ)) + 2 * min x y = x + y := by
  omega

/-! ### 4. Решётчатое неравенство для двушагового оператора T^2 -/

theorem two_step_oscillation_bound (x y z : ℕ) :
    Int.natAbs ((Int.natAbs ((z : ℤ) - (y : ℤ)) : ℤ) - (Int.natAbs ((y : ℤ) - (x : ℤ)) : ℤ)) ≤
      max x (max y z) - min x (min y z) := by
  omega

/-! ### 5. Закон эрозии защитного буфера -/

/-- Длина защитного буфера (число подряд идущих 0 или 2 после ведущей 1) -/
def bufferLen : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | 1 :: x :: xs => if x = 0 ∨ x = 2 then 1 + bufferLen (1 :: xs) else 0
  | _ :: _ :: _ => 0

theorem buffer_erosion_step (xs : List ℕ) :
    bufferLen (step (1 :: xs)) + 1 ≥ bufferLen (1 :: xs) := by
  induction xs with
  | nil => simp [step, bufferLen]
  | cons a rest ih =>
    cases rest with
    | nil =>
      by_cases ha : a = 0 ∨ a = 2 <;> simp [step, bufferLen, ha]
    | cons b ys =>
      by_cases ha : a = 0 ∨ a = 2
      · by_cases hb : b = 0 ∨ b = 2
        · have h_ab : Int.natAbs ((b : ℤ) - (a : ℤ)) = 0 ∨ Int.natAbs ((b : ℤ) - (a : ℤ)) = 2 := by
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
          have h_head : Int.natAbs ((a : ℤ) - 1) = 1 := by
            rcases ha with rfl | rfl <;> decide
          simp only [step, h_head, bufferLen, ha, hb, h_ab, ↓reduceIte]
          omega
        · have h_head : Int.natAbs ((a : ℤ) - 1) = 1 := by
            rcases ha with rfl | rfl <;> decide
          simp only [step, h_head, bufferLen, ha, hb, ↓reduceIte]
          omega
      · simp [bufferLen, ha]

end GilbreathResearch
