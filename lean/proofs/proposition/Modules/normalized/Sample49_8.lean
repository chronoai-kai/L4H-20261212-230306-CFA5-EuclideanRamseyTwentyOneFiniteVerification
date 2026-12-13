import NatCertificate

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 19787367600 =
      [0, 0, 5121436320, 5121436320, 13269175920, 13269175920, 37945187280, 37945187280, 42368245920, 42368245920, 64716331680, 64716331680, 67044257280, 67044257280, 72165693600, 82641358800, 82641358800, 92418646320, 92418646320, 112438806480, 112438806480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 8 19787367600 = 24676011360 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 49 8 0 24676011360 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 49 8 1 24676011360 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 49 8 2 24676011360 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 49 8 3 24676011360 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 49 8 4 24676011360 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 49 8 5 24676011360 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 49 8 6 24676011360 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 49 8 7 24676011360 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 49 8 8 24676011360 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 49 8 9 24676011360 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 49 8 10 24676011360 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 49 8 11 24676011360 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 49 8 12 24676011360 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 49 8 13 24676011360 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 49 8 14 24676011360 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 49 8 15 24676011360 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 49 8 16 24676011360 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 49 8 17 24676011360 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 49 8 18 24676011360 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 49 8 19 24676011360 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 49 8 20 24676011360 = true := by
  decide +kernel

theorem exactSample_49_8 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((24676011360 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 49 8 (by decide) 24676011360 19787367600 ?_ witnessGap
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
