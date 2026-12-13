import NatCertificate

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (12 * (maximumGapScale / 10) : ℕ) 87064417440 =
      [0, 10242872640, 10242872640, 16295479200, 16295479200, 32590958400, 32590958400, 49352022720, 49352022720, 60526065600, 60526065600, 60991650720, 60991650720, 61457235840, 66113087040, 66113087040, 100100800800, 100100800800, 117327450240, 133622929440, 133622929440] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 12 87064417440 = 33987713760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 65 12 0 33987713760 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 65 12 1 33987713760 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 65 12 2 33987713760 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 65 12 3 33987713760 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 65 12 4 33987713760 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 65 12 5 33987713760 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 65 12 6 33987713760 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 65 12 7 33987713760 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 65 12 8 33987713760 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 65 12 9 33987713760 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 65 12 10 33987713760 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 65 12 11 33987713760 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 65 12 12 33987713760 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 65 12 13 33987713760 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 65 12 14 33987713760 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 65 12 15 33987713760 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 65 12 16 33987713760 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 65 12 17 33987713760 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 65 12 18 33987713760 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 65 12 19 33987713760 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 65 12 20 33987713760 = true := by
  decide +kernel

theorem exactSample_65_12 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((12 : ℕ) : ℝ)/10) =
      ((33987713760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 65 12 (by decide) 33987713760 87064417440 ?_ witnessGap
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
