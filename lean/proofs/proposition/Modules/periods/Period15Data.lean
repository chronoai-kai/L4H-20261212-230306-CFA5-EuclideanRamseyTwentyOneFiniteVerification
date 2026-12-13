import TableIntervals

def accepted15 : List (ℕ × ℤ) :=
  []

def rejected15_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,30263032800),
  (2,6285399120),
  (3,3491888400),
  (4,9777287520),
  (5,1163962800),
  (6,6983776800),
  (7,13565457360),
  (8,3259095840),
  (9,23744841120),
  (10,0),
  (11,1163962800),
  (12,2095133040),
  (13,6285399120),
  (14,4655851200),
  (15,3491888400),
  (16,1146055680),
  (17,25607181600),
  (18,1696060080),
  (19,7682154480)]

def rejected15_1 : List (ℕ × ℤ) :=
  [(20,0),
  (21,6983776800),
  (22,12038700960),
  (23,15131516400),
  (24,10475665200),
  (25,5819814000),
  (26,12570798240),
  (27,1396755360),
  (28,9311702400),
  (29,11406835440),
  (30,0),
  (31,931170240),
  (32,3259095840),
  (33,1396755360),
  (34,11512650240),
  (35,1163962800),
  (36,6285399120),
  (37,19787367600),
  (38,32590958400),
  (39,9777287520)]

def rejected15_2 : List (ℕ × ℤ) :=
  [(40,0),
  (41,5946791760),
  (42,698377680),
  (43,4423058640),
  (44,13269175920),
  (45,3491888400),
  (46,6052606560),
  (47,8147739600),
  (48,3491888400),
  (49,4888643760),
  (50,0),
  (51,6983776800),
  (52,2327925600),
  (53,5420741040),
  (54,698377680),
  (55,1163962800),
  (56,9777287520),
  (57,2394437760),
  (58,26771144400),
  (59,3742588080)]

def rejected15_3 : List (ℕ × ℤ) :=
  [(60,0),
  (61,6285399120),
  (62,5121436320),
  (63,2793510720),
  (64,6052606560),
  (65,1163962800),
  (66,20252952720),
  (67,1629547920),
  (68,3893984640),
  (69,10475665200),
  (70,0),
  (71,232792560),
  (72,13967553600),
  (73,7449361920),
  (74,22115293200)]

def rejected15 : List (ℕ × ℤ) := rejected15_0 ++ rejected15_1 ++ rejected15_2 ++ rejected15_3

theorem checked_keys_15 : (accepted15.map Prod.fst).toFinset ∪
    (rejected15.map Prod.fst).toFinset = Finset.range (5*15) := by
  decide +kernel

theorem period_card_15 : (tablePeriodIntervals 15 accepted15).card = 0 := by
  decide +kernel

theorem admissible_15 : ∀ entry ∈ accepted15, tableEntryAdmissible 15 entry := by
  simp [accepted15]

private theorem rejection_0 : rejectionChecks 15 rejected15_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 15 rejected15_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 15 rejected15_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 15 rejected15_3 = true := by
  decide +kernel

theorem checked_rejections_15 : ∀ entry ∈ rejected15,
    (((15-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((15 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 15 (by decide)
  simp only [rejected15, rejectionChecks_append,
    show (rejectionChecks 15 rejected15_0) = true from rejection_0, show (rejectionChecks 15 rejected15_1) = true from rejection_1, show (rejectionChecks 15 rejected15_2) = true from rejection_2, show (rejectionChecks 15 rejected15_3) = true from rejection_3, Bool.and_true]
