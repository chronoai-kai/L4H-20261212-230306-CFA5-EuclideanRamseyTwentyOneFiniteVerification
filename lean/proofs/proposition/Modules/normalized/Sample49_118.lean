import NatCertificate

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (118 * (maximumGapScale / 10) : ℕ) 72864071280 =
      [0, 13734761040, 14898723840, 26771144400, 54473459040, 54473459040, 56801384640, 60526065600, 62155613520, 67509842400, 74959204320, 83106943920, 84969284400, 86598832320, 89625135600, 95212157040, 97772875200, 102428726400, 104523859440, 105920614800, 113835561840] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 118 72864071280 = 27702314640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 49 118 0 27702314640 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 49 118 1 27702314640 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 49 118 2 27702314640 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 49 118 3 27702314640 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 49 118 4 27702314640 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 49 118 5 27702314640 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 49 118 6 27702314640 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 49 118 7 27702314640 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 49 118 8 27702314640 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 49 118 9 27702314640 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 49 118 10 27702314640 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 49 118 11 27702314640 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 49 118 12 27702314640 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 49 118 13 27702314640 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 49 118 14 27702314640 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 49 118 15 27702314640 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 49 118 16 27702314640 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 49 118 17 27702314640 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 49 118 18 27702314640 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 49 118 19 27702314640 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 49 118 20 27702314640 = true := by
  decide +kernel

theorem exactSample_49_118 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((118 : ℕ) : ℝ)/10) =
      ((27702314640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 49 118 (by decide) 27702314640 72864071280 ?_ witnessGap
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
