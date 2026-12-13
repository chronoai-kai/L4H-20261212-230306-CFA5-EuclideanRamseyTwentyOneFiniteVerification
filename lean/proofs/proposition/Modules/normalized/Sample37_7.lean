import NatCertificate

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 50105175120 =
      [0, 82162080, 1506304800, 7285037760, 10133323200, 11667015360, 12735122400, 19992772800, 20704844160, 25059434400, 25415470080, 26867000160, 31906274400, 34398524160, 34398524160, 53268415200, 55404629280, 65537952480, 68742273600, 71371460160, 73151638560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 7 50105175120 = 18869891040 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 37 7 0 18869891040 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 37 7 1 18869891040 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 37 7 2 18869891040 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 37 7 3 18869891040 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 37 7 4 18869891040 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 37 7 5 18869891040 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 37 7 6 18869891040 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 37 7 7 18869891040 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 37 7 8 18869891040 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 37 7 9 18869891040 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 37 7 10 18869891040 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 37 7 11 18869891040 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 37 7 12 18869891040 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 37 7 13 18869891040 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 37 7 14 18869891040 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 37 7 15 18869891040 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 37 7 16 18869891040 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 37 7 17 18869891040 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 37 7 18 18869891040 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 37 7 19 18869891040 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 37 7 20 18869891040 = true := by
  decide +kernel

theorem exactSample_37_7 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((18869891040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 37 7 (by decide) 18869891040 50105175120 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
