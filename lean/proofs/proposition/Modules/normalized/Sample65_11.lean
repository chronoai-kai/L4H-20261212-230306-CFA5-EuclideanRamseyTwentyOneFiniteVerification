import NatCertificate

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 70148158080 =
      [0, 0, 775975200, 12493200720, 17149051920, 26072766720, 29176667520, 31504593120, 34530896400, 36082846800, 37867589760, 39186747600, 69139390320, 69139390320, 78606287760, 92185853760, 101652751200, 129044675760, 132381369120, 140063523600, 145107362400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 11 70148158080 = 29952642720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 65 11 0 29952642720 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 65 11 1 29952642720 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 65 11 2 29952642720 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 65 11 3 29952642720 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 65 11 4 29952642720 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 65 11 5 29952642720 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 65 11 6 29952642720 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 65 11 7 29952642720 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 65 11 8 29952642720 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 65 11 9 29952642720 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 65 11 10 29952642720 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 65 11 11 29952642720 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 65 11 12 29952642720 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 65 11 13 29952642720 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 65 11 14 29952642720 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 65 11 15 29952642720 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 65 11 16 29952642720 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 65 11 17 29952642720 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 65 11 18 29952642720 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 65 11 19 29952642720 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 65 11 20 29952642720 = true := by
  decide +kernel

theorem exactSample_65_11 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((29952642720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 65 11 (by decide) 29952642720 70148158080 ?_ witnessGap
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
