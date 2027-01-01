namespace GilbreathResearch

/-- Один шаг треугольника Гильбрайта: модули разностей соседних элементов -/
def step : List Nat → List Nat
  | [] => []
  | [_] => []
  | x :: y :: xs => Int.natAbs ((y : Int) - (x : Int)) :: step (y :: xs)

/-- Вспомогательный предикат: все элементы списка принадлежат {0, 2} -/
def AllZeroOrTwo (l : List Nat) : Prop :=
  ∀ x ∈ l, x = 0 ∨ x = 2

/-! ### 1. Теорема о поглощающем инварианте {1, 0, 2} -/

lemma step_allZeroOrTwo {l : List Nat} (h : AllZeroOrTwo l) : AllZeroOrTwo (step l) := by
  induction l with
  | nil =>
    intro z hz
    simp [step] at hz
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro z hz
      simp [step] at hz
    | cons y ys =>
      intro z hz
      simp only [step, List.mem_cons] at hz
      rcases hz with rfl | hz_tail
      · have hx : x = 0 ∨ x = 2 := h x (List.Mem.head _)
        have hy : y = 0 ∨ y = 2 := h y (List.Mem.tail _ (List.Mem.head _))
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
      · exact ih (fun w hw => h w (List.Mem.tail _ hw)) z hz_tail

theorem gilbreath_invariant_102 {a : Nat} {xs : List Nat}
    (ha : a = 0 ∨ a = 2) (hxs : AllZeroOrTwo xs) :
    ∃ b : Nat, ∃ ys : List Nat,
      step (1 :: a :: xs) = 1 :: b :: ys ∧ (b = 0 ∨ b = 2) ∧ AllZeroOrTwo ys := by
  cases xs with
  | nil =>
    rcases ha with rfl | rfl
    · refine ⟨0, [], ?_, Or.inl rfl, ?_⟩
      · decide
      · intro z hz; simp at hz
    · refine ⟨2, [], ?_, Or.inr rfl, ?_⟩
      · decide
      · intro z hz; simp at hz
  | cons y ys =>
    have hy : y = 0 ∨ y = 2 := hxs y (List.Mem.head _)
    have h_step_tail : AllZeroOrTwo (step (a :: y :: ys)) := by
      apply step_allZeroOrTwo
      intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact ha
      · exact hxs w hw'
    have h_head : Int.natAbs ((a : Int) - 1) = 1 := by
      rcases ha with rfl | rfl <;> decide
    have h_second : Int.natAbs ((y : Int) - (a : Int)) = 0 ∨ Int.natAbs ((y : Int) - (a : Int)) = 2 := by
      rcases ha with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
    refine ⟨Int.natAbs ((y : Int) - (a : Int)), step (y :: ys), ?_, h_second, ?_⟩
    · simp [step, h_head]
    · intro w hw
      exact h_step_tail w (List.Mem.tail _ hw)

/-! ### 2. Лемма о двухшаговом сжатии алфавита {0, 2, 4} -/

theorem two_step_compression_024 {a₂ a₃ : Nat} {xs : List Nat}
    (ha₂ : a₂ = 0 ∨ a₂ = 2 ∨ a₂ = 4) (ha₃ : a₃ = 0 ∨ a₃ = 2 ∨ a₃ = 4) :
    (step (step (1 :: a₂ :: a₃ :: xs))).head? = some 3 ↔ a₂ = 4 ∧ a₃ = 4 := by
  simp only [step, List.head?_cons, Option.some.injEq]
  rcases ha₂ with rfl | rfl | rfl <;> rcases ha₃ with rfl | rfl | rfl <;> decide

/-! ### 3. Тождество L1-диссипации для неотрицательных целых чисел -/

theorem abs_sub_eq_add_sub_two_min (x y : Nat) :
    Int.natAbs ((x : Int) - (y : Int)) + 2 * min x y = x + y := by
  omega

/-! ### 4. Решётчатое неравенство для двушагового оператора T^2 -/

theorem two_step_oscillation_bound (x y z : Nat) :
    Int.natAbs ((Int.natAbs ((z : Int) - (y : Int)) : Int) - (Int.natAbs ((y : Int) - (x : Int)) : Int)) ≤
      max x (max y z) - min x (min y z) := by
  omega

/-! ### 5. Закон эрозии защитного буфера -/

/-- Длина защитного буфера (число подряд идущих 0 или 2 после ведущей 1) -/
def bufferLen : List Nat → Nat
  | [] => 0
  | [_] => 0
  | 1 :: x :: xs => if x = 0 ∨ x = 2 then 1 + bufferLen (1 :: xs) else 0
  | _ :: _ :: _ => 0

theorem buffer_erosion_step (xs : List Nat) :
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
        · have h_ab : Int.natAbs ((b : Int) - (a : Int)) = 0 ∨ Int.natAbs ((b : Int) - (a : Int)) = 2 := by
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
          have h_head : Int.natAbs ((a : Int) - 1) = 1 := by
            rcases ha with rfl | rfl <;> decide
          simp only [step, h_head, bufferLen, ha, hb, h_ab, ↓reduceIte]
          omega
        · have h_head : Int.natAbs ((a : Int) - 1) = 1 := by
            rcases ha with rfl | rfl <;> decide
          simp only [step, h_head, bufferLen, ha, hb, ↓reduceIte]
          omega
      · simp [bufferLen, ha]

end GilbreathResearch
