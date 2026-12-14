import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 349188840 (.node 232792560 (.leaf 33256080) (.leaf 281801520)) (.node 387987600 (.leaf 365816880) (.leaf 402096240))) (.node 1330243200 (.node 931170240 (.leaf 698377680) (.leaf 1251260010)) (.node 1665362160 (.leaf 1417918320) (.leaf 1804142340))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2560718160 (.node 2250328080 (.node 2095133040 (.leaf 1939938000) (.leaf 2153331180)) (.node 2310018480 (.leaf 2294669520) (.leaf 2433740400))) (.node 3026303280 (.node 2954674800 (.leaf 2627230320) (.leaf 2959791120)) (.node 3292351920 (.leaf 3271348080) (.leaf 3491888400))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4423058640 (.node 3724680960 (.node 3647083440 (.leaf 3624912720) (.leaf 3661192080)) (.node 3957473520 (.leaf 3841077240) (.leaf 4190266080))) (.node 4924458000 (.node 4589339040 (.leaf 4510355850) (.leaf 4677014160)) (.node 5199033840 (.leaf 5121436320) (.leaf 5354228880))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6285399120 (.node 5692836240 (.node 5553765360 (.leaf 5509423920) (.leaf 5569114320)) (.node 6213770640 (.leaf 5819814000) (.leaf 6218886960))) (.node 6750984240 (.node 6551447760 (.leaf 6530443920) (.leaf 6708658320)) (.node 6884008560 (.leaf 6867380520) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5412427020 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3608284680 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8183553840 (.node 7682154480 (.node 7216569360 (.leaf 7100173080) (.leaf 7449361920)) (.node 7848434880 (.leaf 7769451690) (.leaf 7936110000))) (.node 8613324720 (.node 8458129680 (.leaf 8380532160) (.leaf 8513556480)) (.node 8768519760 (.leaf 8671522860) (.leaf 8828210160))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10010080080 (.node 9519990480 (.node 9078909840 (.leaf 8962513560) (.leaf 9477982800)) (.node 9810543600 (.leaf 9544494960) (.leaf 9967754160))) (.node 10320470160 (.node 10143104400 (.leaf 10126476360) (.leaf 10242872640)) (.node 10475665200 (.leaf 10359268920) (.leaf 10797993360))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8951932080 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11772652320 (.node 11406835440 (.node 11107530720 (.leaf 11028547530) (.leaf 11195205840)) (.node 11639628000 (.leaf 11442649680) (.leaf 11717225520))) (.node 12087306000 (.node 11930618700 (.leaf 11872420560) (.leaf 12027615600)) (.node 12338005680 (.leaf 12211027920) (.leaf 12737078640))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13501968480 (.node 13226850000 (.node 12832689870 (.leaf 12803590800) (.leaf 13069639440)) (.node 13385572200 (.leaf 13269175920) (.leaf 13402200240))) (.node 14057089200 (.node 13618364760 (.leaf 13579566000) (.leaf 13734761040)) (.node 14200346160 (.leaf 14067321840) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12779086320 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10941250320 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6983776800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15346401840 (.node 15031748160 (.node 14701745520 (.leaf 14665931280) (.leaf 14898723840)) (.node 15189714540 (.leaf 15131516400) (.leaf 15286711440))) (.node 15768632880 (.node 15470123760 (.leaf 15441906480) (.leaf 15597101520)) (.node 16062686640 (.leaf 15996174480) (.leaf 16091785710))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16916259360 (.node 16661296080 (.node 16528271760 (.leaf 16485945840) (.leaf 16644668040)) (.node 16838661840 (.leaf 16761064320) (.leaf 16877460600))) (.node 17459442000 (.node 17316185040 (.leaf 16993856880) (.leaf 17326417680)) (.node 17925027120 (.leaf 17501767920) (.leaf 17960841360))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16328735280 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19027728720 (.node 18545807280 (.node 18390612240 (.leaf 18290844000) (.leaf 18448810380)) (.node 18729219600 (.leaf 18701002320) (.leaf 18856197360))) (.node 19587831120 (.node 19321782480 (.leaf 19255270320) (.leaf 19350881550)) (.node 19787367600 (.leaf 19745041680) (.leaf 19903763880))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20718537840 (.node 20175355200 (.node 20020160160 (.leaf 19930624560) (.leaf 20136556440)) (.node 20575280880 (.leaf 20252952720) (.leaf 20585513520))) (.node 21219937200 (.node 20834934120 (.leaf 20760863760) (.leaf 21184122960)) (.node 21549939840 (.leaf 21416915520) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19920391920 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18157819680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 22348085760 (.node 21988315440 (.node 21804903120 (.leaf 21707906220) (.leaf 21960098160)) (.node 22057095060 (.leaf 22017275280) (.leaf 22115293200))) (.node 23004137520 (.node 22580878320 (.leaf 22514366160) (.leaf 22609977390)) (.node 23162859720 (.leaf 23046463440) (.leaf 23179487760))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 23844609360 (.node 23512048560 (.node 23395652280 (.leaf 23279256000) (.leaf 23434451040)) (.node 23744841120 (.leaf 23628444840) (.leaf 23834376720))) (.node 24479033040 (.node 24019959600 (.leaf 23977633680) (.leaf 24443218800)) (.node 24809035680 (.leaf 24676011360) (.leaf 24908803920))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23189720400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 25607181600 (.node 25276371120 (.node 25219194000 (.leaf 25063998960) (.leaf 25247411280)) (.node 25374389040 (.leaf 25316190900) (.leaf 25474157280))) (.node 26305559280 (.node 25869073230 (.leaf 25839974160) (.leaf 26263233360)) (.node 26448816240 (.leaf 26438583600) (.leaf 26538351840))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 54491366160 (.node 53846709840 (.node 53775081360 (.leaf 26771144400) (.leaf 53841593520)) (.node 54240666480 (.leaf 54174154320) (.leaf 54367644240))) (.node 54861446640 (.node 54648053460 (.leaf 54506715120) (.leaf 54706251600)) (.node 54997242300 (.leaf 54939044160) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 26654748120 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 24967002060 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21649708080 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14454301680 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 56399288400 (.node 55550124630 (.node 55383466320 (.leaf 55171836720) (.leaf 55471141440)) (.node 56103006960 (.leaf 55870214400) (.leaf 56335799520))) (.node 56461149360 (.node 56435567760 (.leaf 56413397040) (.leaf 56452195800)) (.node 56519583120 (.leaf 56490994560) (.leaf 56568592080))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 57750462000 (.node 57354266970 (.node 57100689360 (.leaf 57034177200) (.leaf 57105805680)) (.node 57499762320 (.leaf 57433250160) (.leaf 57626740080))) (.node 58120542480 (.node 57907149300 (.leaf 57765810960) (.leaf 57965347440)) (.node 58275737520 (.leaf 58256338140) (.leaf 58430932560))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 56801384640 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 59711291640 (.node 59395358880 (.node 59129310240 (.leaf 58730237280) (.leaf 59362102800)) (.node 59594895360 (.leaf 59509129680) (.leaf 59658384240))) (.node 60060480480 (.node 59750090400 (.leaf 59720245200) (.leaf 59827687920)) (.node 60359785200 (.leaf 60293273040) (.leaf 60364901520))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 61379638320 (.node 61009557840 (.node 60692346000 (.leaf 60674206320) (.leaf 60758858160)) (.node 61166245140 (.leaf 61024906800) (.leaf 61224443280))) (.node 61901658000 (.node 61534833360 (.leaf 61515433980) (.leaf 61690028400)) (.node 62155613520 (.leaf 61989333120) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 60613362810 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 58642562160 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 63009186240 (.node 62853991200 (.node 62654454720 (.leaf 62621198640) (.leaf 62768225520)) (.node 62970387480 (.leaf 62917480080) (.leaf 62979341040))) (.node 63552368880 (.node 63203180040 (.leaf 63086783760) (.leaf 63319576320)) (.node 63623997360 (.leaf 63618881040) (.leaf 63872458650))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 64949124240 (.node 64483539120 (.node 64017954000 (.leaf 63951441840) (.leaf 64284002640)) (.node 64774529820 (.leaf 64638734160) (.leaf 64793929200))) (.node 65647501920 (.node 65414709360 (.leaf 65160753840) (.leaf 65593780560)) (.node 65913550560 (.leaf 65757772080) (.leaf 66113087040))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 63933302160 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 66883093200 (.node 66462275880 (.node 66238436880 (.leaf 66229483320) (.leaf 66345879600)) (.node 66811464720 (.leaf 66578672160) (.leaf 66877976880))) (.node 67277049840 (.node 67192398000 (.leaf 67131554490) (.leaf 67210537680)) (.node 67742634960 (.leaf 67543098480) (.leaf 67875659280))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 68906597760 (.node 68324616360 (.node 68053025040 (.leaf 68033625660) (.leaf 68208220080)) (.node 68673805200 (.leaf 68419849680) (.leaf 68852876400))) (.node 69435671760 (.node 69172646400 (.leaf 69016867920) (.leaf 69372182880)) (.node 69497532720 (.leaf 69488579160) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 67897830000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 66176575920 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 62388406080 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 70451493840 (.node 70070560560 (.node 69721371720 (.leaf 69682572960) (.leaf 69837768000)) (.node 70142189040 (.leaf 70137072720) (.leaf 70390650330))) (.node 71001730800 (.node 70536145680 (.leaf 70469633520) (.leaf 70802194320)) (.node 71156925840 (.leaf 71134755120) (.leaf 71292721500))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 72694767600 (.node 72111972240 (.node 71932901040 (.leaf 71467315920) (.leaf 72006414480)) (.node 72194792670 (.leaf 72165693600) (.leaf 72431742240))) (.node 72941668800 (.node 72756628560 (.leaf 72747675000) (.leaf 72864071280)) (.node 73096863840 (.leaf 72980467560) (.leaf 73329656400))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 71312120880 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 74571216720 (.node 74260826640 (.node 73795241520 (.leaf 73710589680) (.leaf 74061290160)) (.node 74416021680 (.leaf 74393850960) (.leaf 74551817340))) (.node 75371068080 (.node 75191996880 (.leaf 74726411760) (.leaf 75265510320)) (.node 75453888510 (.leaf 75424789440) (.leaf 75690838080))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 76588752240 (.node 76200764640 (.node 76015724400 (.leaf 76006770840) (.leaf 76123167120)) (.node 76278362160 (.leaf 76239563400) (.leaf 76355959680))) (.node 77519922480 (.node 77054337360 (.leaf 76969685520) (.leaf 77320386000)) (.node 77675117520 (.leaf 77652946800) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 75953863440 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 73396168560 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 78949933920 (.node 78451092720 (.node 77985507600 (.leaf 77830312560) (.leaf 78255056880)) (.node 78683885280 (.leaf 78630163920) (.leaf 78712984350))) (.node 79382262960 (.node 79265866680 (.leaf 79212959280) (.leaf 79274820240)) (.node 79537458000 (.leaf 79498659240) (.leaf 79615055520))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 81089408400 (.node 80579481840 (.node 80228781360 (.leaf 80197036920) (.leaf 80313433200)) (.node 80912042640 (.leaf 80779018320) (.leaf 81070009020))) (.node 81514152720 (.node 81399798480 (.leaf 81244603440) (.leaf 81419197860)) (.node 81889259760 (.leaf 81710188560) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 79847848080 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 82990547640 (.node 82641358800 (.node 82260425520 (.leaf 81972080190) (.leaf 82524962520)) (.node 82796553840 (.leaf 82757755080) (.leaf 82874151360))) (.node 83838577680 (.node 83487877200 (.leaf 83106943920) (.leaf 83572529040)) (.node 84038114160 (.leaf 83859042960) (.leaf 84171138480))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 85168820880 (.node 84678293700 (.node 84503699280 (.leaf 84348504240) (.leaf 84658894320)) (.node 84969284400 (.leaf 84836260080) (.leaf 85148355600))) (.node 85900454640 (.node 85434869520 (.leaf 85231176030) (.leaf 85519521360)) (.node 86133247200 (.leaf 86016850920) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 84329104860 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 81909725040 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 77810913180 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 69604975440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 55016641680 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 51 7 26072766720) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (51 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 20252952720 =
      [0, 11639628000, 11639628000, 15829894080, 15829894080, 41902660800, 41902660800, 43299416160, 54939044160, 54939044160, 57266969760, 57266969760, 71700108480, 89857928160, 89857928160, 95444949600, 95444949600, 96841704960, 109412503200, 109412503200, 115930694880] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 51 7 20252952720 = 26072766720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 51 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 51 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 51 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 51 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 51 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 51 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 51 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 51 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 51 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 51 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 51 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 51 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 51 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 51 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 51 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 51 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 51 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 51 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 51 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 51 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 51 7 20 phases = true := by
  decide +kernel

theorem exactSample_51_7 :
    ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((26072766720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 51 7 (by decide) 26072766720 20252952720 phases ?_ phasesBound witnessGap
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
