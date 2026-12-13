import NatCertificate

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (91 * (maximumGapScale / 10) : ℕ) 3841077240 =
      [0, 10475665200, 40273112880, 40273112880, 43765001280, 48304456200, 49002833880, 63203180040, 73096863840, 74493619200, 85318473240, 85551265800, 87995587680, 88461172800, 98936838000, 99868008240, 107200973880, 107666559000, 108364936680, 114650335800, 129316267080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 91 3841077240 = 29797447680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 57 91 0 29797447680 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 57 91 1 29797447680 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 57 91 2 29797447680 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 57 91 3 29797447680 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 57 91 4 29797447680 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 57 91 5 29797447680 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 57 91 6 29797447680 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 57 91 7 29797447680 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 57 91 8 29797447680 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 57 91 9 29797447680 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 57 91 10 29797447680 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 57 91 11 29797447680 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 57 91 12 29797447680 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 57 91 13 29797447680 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 57 91 14 29797447680 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 57 91 15 29797447680 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 57 91 16 29797447680 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 57 91 17 29797447680 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 57 91 18 29797447680 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 57 91 19 29797447680 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 57 91 20 29797447680 = true := by
  decide +kernel

theorem exactSample_57_91 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((91 : ℕ) : ℝ)/10) =
      ((29797447680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 57 91 (by decide) 29797447680 3841077240 ?_ witnessGap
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
