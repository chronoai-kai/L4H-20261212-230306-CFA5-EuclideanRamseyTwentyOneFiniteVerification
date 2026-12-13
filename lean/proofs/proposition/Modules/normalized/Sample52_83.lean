import NatCertificate

private theorem witnessPoints :
    intSortedPoints (52 * maximumGapScale : ℕ) 21
      (83 * (maximumGapScale / 10) : ℕ) 3569485920 =
      [0, 9311702400, 36626029440, 36626029440, 39729930240, 43842598800, 44773769040, 57499762320, 66423477120, 68285817600, 77675117520, 77985507600, 80080640640, 80701420800, 90013123200, 91254683520, 97540082640, 98160862800, 99092033040, 104368664400, 117715437840] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 52 83 3569485920 = 27314327040 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 52 83 0 27314327040 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 52 83 1 27314327040 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 52 83 2 27314327040 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 52 83 3 27314327040 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 52 83 4 27314327040 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 52 83 5 27314327040 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 52 83 6 27314327040 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 52 83 7 27314327040 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 52 83 8 27314327040 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 52 83 9 27314327040 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 52 83 10 27314327040 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 52 83 11 27314327040 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 52 83 12 27314327040 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 52 83 13 27314327040 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 52 83 14 27314327040 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 52 83 15 27314327040 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 52 83 16 27314327040 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 52 83 17 27314327040 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 52 83 18 27314327040 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 52 83 19 27314327040 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 52 83 20 27314327040 = true := by
  decide +kernel

theorem exactSample_52_83 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((83 : ℕ) : ℝ)/10) =
      ((27314327040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 52 83 (by decide) 27314327040 3569485920 ?_ witnessGap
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
