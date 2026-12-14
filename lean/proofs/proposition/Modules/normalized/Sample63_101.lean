import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 465585120 (.node 257297040 (.leaf 232792560) (.leaf 275118480)) (.node 734191920 (.leaf 698377680) (.leaf 814773960))) (.node 1396755360 (.node 994659120 (.leaf 967926960) (.leaf 1163962800)) (.node 1876034160 (.leaf 1629547920) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3200897700 (.node 2677114440 (.node 2560718160 (.leaf 2327925600) (.leaf 2632346640)) (.node 3026303280 (.leaf 2725042320) .empty)) (.node 4190266080 (.node 3957473520 (.leaf 3491888400) (.leaf 4015671660)) (.node 4530501360 (.leaf 4423058640) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2095133040 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5587021440 (.node 5142599280 (.node 4888643760 (.leaf 4655851200) (.leaf 5121436320)) (.node 5354228880 (.leaf 5208733530) .empty)) (.node 6052606560 (.node 5819814000 (.leaf 5765039280) (.leaf 5862139920)) (.node 6401795400 (.leaf 6285399120) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7449361920 (.node 6750984240 (.node 6581680560 (.leaf 6518191680) (.leaf 6614047440)) (.node 7301221200 (.leaf 7216569360) .empty)) (.node 8020761840 (.node 7682154480 (.leaf 7594857270) (.leaf 7976208240)) (.node 8219368080 (.leaf 8147739600) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6428656080 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4539454920 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9602693100 (.node 8787919140 (.node 8613324720 (.leaf 8326810800) (.leaf 8686838160)) (.node 9311702400 (.leaf 9078909840) (.leaf 9544494960))) (.node 10224965520 (.node 10117522800 (.leaf 10010080080) (.leaf 10126476360)) (.node 10503052560 (.leaf 10475665200) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11872420560 (.node 11406835440 (.node 11174042880 (.leaf 10941250320) (.leaf 11352060720)) (.node 11639628000 (.leaf 11449161360) .empty)) (.node 12338005680 (.node 12015677520 (.leaf 11988816840) (.leaf 12168702000)) (.node 12888242640 (.leaf 12803590800) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10708457760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13913832240 (.node 13607783280 (.node 13269175920 (.leaf 13181878710) (.leaf 13560166620)) (.node 13851157320 (.leaf 13734761040) .empty)) (.node 14392057680 (.node 14327323920 (.leaf 14200346160) (.leaf 14374940580)) (.node 14898723840 (.leaf 14665931280) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16295479200 (.node 15811986960 (.node 15568002450 (.leaf 15241065840) (.leaf 15695119440)) (.node 16062686640 (.leaf 15946290360) .empty)) (.node 16993856880 (.node 16528271760 (.leaf 16405749360) (.leaf 16761064320)) (.node 17575838280 (.leaf 17226649440) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15131516400 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13036383360 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8264135880 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19194804720 (.node 18623404800 (.node 18390612240 (.leaf 17954126190) (.leaf 18475264080)) (.node 19130070960 (.leaf 18856197360) (.leaf 19147188060))) (.node 19787367600 (.node 19500853680 (.leaf 19321782480) (.leaf 19608296400)) (.node 19961962020 (.leaf 19914345360) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21399008400 (.node 20718537840 (.node 20485745280 (.leaf 20252952720) (.leaf 20633886000)) (.node 21353426640 (.leaf 21067726680) .empty)) (.node 22115293200 (.node 21533311800 (.leaf 21506451120) (.leaf 21882500640)) (.node 22580878320 (.leaf 22348085760) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19979079120 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23868084240 (.node 23395652280 (.node 23046463440 (.leaf 23019076080) (.leaf 23297163120)) (.node 23541147630 (.leaf 23414030640) .empty)) (.node 24443218800 (.node 24124660560 (.leaf 23977633680) (.leaf 24210426240)) (.node 24781826160 (.leaf 24734209500) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 26072766720 (.node 25501366800 (.node 25257992760 (.leaf 25195317840) (.leaf 25374389040)) (.node 25927271370 (.leaf 25839974160) .empty)) (.node 26940448080 (.node 26305559280 (.leaf 26220907440) (.leaf 26771144400)) (.node 27093472560 (.leaf 27003936960) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24908803920 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22813670880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28400692320 (.node 27702314640 (.node 27469522080 (.leaf 27236729520) (.leaf 27659988720)) (.node 27935107200 (.leaf 27757089360) (.leaf 28167899760))) (.node 28982673720 (.node 28633484880 (.leaf 28606097520) (.leaf 28866277440)) (.node 29099070000 (.leaf 28991627280) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30845014200 (.node 30321230940 (.node 29797447680 (.leaf 29564655120) (.leaf 30030240240)) (.node 30782339280 (.leaf 30495825360) .empty)) (.node 31426995600 (.node 30961410480 (.leaf 30889782000) (.leaf 31132941840)) (.node 31646094480 (.leaf 31514292810) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29506456980 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 32590958400 (.node 32358165840 (.node 31843571760 (.leaf 31807928880) (.leaf 31892580720)) (.node 32527469520 (.leaf 32495102640) .empty)) (.node 32823750960 (.node 32707354680 (.leaf 32680494000) (.leaf 32787936720)) (.node 33247010160 (.leaf 33056543520) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 34453298880 (.node 33966550800 (.node 33754921200 (.leaf 33522128640) (.leaf 33900416550)) (.node 34220506320 (.leaf 33987713760) .empty)) (.node 34918884000 (.node 34578648720 (.leaf 34569695160) (.leaf 34686091440)) (.node 35151676560 (.leaf 35093478420) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 33289336080 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 31659788160 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 27120333240 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17710141680 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 36548431920 (.node 36286540290 (.node 35908252380 (.leaf 35733657960) (.leaf 36082846800)) (.node 36432035640 (.leaf 36384107760) (.leaf 36476803440))) (.node 37479602160 (.node 37014017040 (.leaf 36781224480) (.leaf 37233115920)) (.node 37945187280 (.leaf 37712394720) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 39341942640 (.node 38410772400 (.node 38294376120 (.leaf 38177979840) (.leaf 38374958160)) (.node 38851853040 (.leaf 38834031600) .empty)) (.node 39865725900 (.node 39562482960 (.leaf 39553572240) (.leaf 39807527760)) (.node 40273112880 (.leaf 40040320320) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 38114490960 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 42063824880 (.node 41122121040 (.node 40738698000 (.leaf 40680499860) (.leaf 40992653520)) (.node 41873561730 (.leaf 41204283120) .empty)) (.node 42601038480 (.node 42171267600 (.leaf 42135453360) (.leaf 42251849640)) (.node 43066623600 (.leaf 42833831040) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 87180813720 (.node 86831624880 (.node 86577669360 (.leaf 86511535110) (.leaf 86598832320)) (.node 87064417440 (.leaf 86889823020) .empty)) (.node 87704596980 (.node 87297210000 (.leaf 87189767280) (.leaf 87530002560)) (.node 88016750640 (.leaf 87762795120) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 86366039760 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 40505905440 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 89625135600 (.node 89087922000 (.node 88897658850 (.leaf 88228380240) (.leaf 88995226320)) (.node 89195364720 (.leaf 89159550480) (.leaf 89275946760))) (.node 90556305840 (.node 90090720720 (.leaf 89857928160) (.leaf 90323513280)) (.node 90986076720 (.leaf 90905494680) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 92476844460 (.node 92035223280 (.node 91445150160 (.leaf 91283782590) (.leaf 91953061200)) (.node 92418646320 (.leaf 92164690800) .empty)) (.node 93291618420 (.node 92884231440 (.leaf 92651438880) (.leaf 93117024000)) (.node 93594861360 (.leaf 93349816560) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 91021890960 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 95212157040 (.node 94746571920 (.node 94323312720 (.leaf 93815401680) (.leaf 94397383080)) (.node 94862968200 (.leaf 94782386160) .empty)) (.node 96608912400 (.node 95677742160 (.leaf 95444949600) (.leaf 96143327280)) (.node 96725308680 (.leaf 96680540880) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 98238460320 (.node 97622244720 (.node 97074497520 (.leaf 96870804030) (.leaf 97540082640)) (.node 98063865900 (.leaf 98005667760) .empty)) (.node 98704045440 (.node 98578695600 (.leaf 98471252880) (.leaf 98587649160)) (.node 99169630560 (.leaf 98936838000) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 96773236560 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 93603772080 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 88146218160 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 100369407600 (.node 99868008240 (.node 99402423120 (.leaf 99256927770) (.leaf 99635215680)) (.node 100100800800 (.leaf 99910334160) (.leaf 100333593360))) (.node 100603142640 (.node 100476850320 (.leaf 100449989640) (.leaf 100566385920)) (.node 100662241680 (.leaf 100629874800) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 101963141280 (.node 101349415440 (.node 101264763600 (.leaf 101031971040) (.leaf 101313772560)) (.node 101730348720 (.leaf 101511249840) .empty)) (.node 102661518960 (.node 102267562320 (.leaf 102195933840) (.leaf 102312330120)) (.node 103127104080 (.leaf 102836113380) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 100799178480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 104523859440 (.node 104165717040 (.node 103650887340 (.leaf 103592689200) (.leaf 104058274320)) (.node 104291066880 (.leaf 104174670600) .empty)) (.node 104989444560 (.node 104777814960 (.leaf 104756652000) (.leaf 104843949210)) (.node 105400254960 (.leaf 105222237120) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 106216896240 (.node 106037011080 (.node 105687822240 (.leaf 105497355600) (.leaf 105920614800)) (.node 106153407360 (.leaf 106063871760) .empty)) (.node 106936436880 (.node 106386199920 (.leaf 106249263120) (.leaf 106851785040)) (.node 107230072950 (.leaf 107084577600) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 105455029680 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 103359896640 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 108714125520 (.node 107962026480 (.node 107782955280 (.leaf 107655977520) (.leaf 107899351560)) (.node 108322053840 (.leaf 108248540400) (.leaf 108423134820))) (.node 109179710640 (.node 109032683760 (.leaf 108946918080) (.leaf 109063314360)) (.node 109289260080 (.leaf 109237908780) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 110343673440 (.node 109860181200 (.node 109752738480 (.leaf 109645295760) (.leaf 109761692040)) (.node 110138268240 (.leaf 110110880880) .empty)) (.node 111274843680 (.node 110809258560 (.leaf 110576466000) (.leaf 111042051120)) (.node 111624032520 (.leaf 111507636240) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 109616196690 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 113195382300 (.node 112523458320 (.node 111803917680 (.leaf 111758335920) (.leaf 112438806480)) (.node 112904391600 (.leaf 112671599040) .empty)) (.node 113835561840 (.node 113369976720 (.leaf 113242998960) (.leaf 113549047920)) (.node 114010156260 (.leaf 113962539600) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 115447202640 (.node 114766732080 (.node 114533939520 (.leaf 114301146960) (.leaf 114682080240)) (.node 115203218130 (.leaf 114876281520) .empty)) (.node 116040965040 (.node 115697902320 (.leaf 115581506040) (.leaf 115930694880)) (.node 116396280000 (.leaf 116163487440) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 114027273360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 111650893200 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 107317370160 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 99190793520 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 35617261680 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 63 101 34453298880) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (101 * (maximumGapScale / 10) : ℕ) 89625135600 =
      [0, 3259095840, 8380532160, 20020160160, 26538351840, 33522128640, 40971490560, 75424789440, 75424789440, 82408566240, 85202076960, 95444949600, 106153407360, 111740428800, 124776812160, 125707982400, 127104737760, 128967078240, 137347610400, 141072291360, 145262557440] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 101 89625135600 = 34453298880 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 63 101 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 63 101 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 63 101 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 63 101 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 63 101 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 63 101 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 63 101 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 63 101 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 63 101 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 63 101 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 63 101 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 63 101 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 63 101 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 63 101 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 63 101 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 63 101 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 63 101 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 63 101 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 63 101 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 63 101 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 63 101 20 phases = true := by
  decide +kernel

theorem exactSample_63_101 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((101 : ℕ) : ℝ)/10) =
      ((34453298880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 63 101 (by decide) 34453298880 89625135600 phases ?_ phasesBound witnessGap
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
