import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 271591320 (.node 77597520 (.node 33256080 (.leaf 21162960) (.leaf 66512160)) (.node 190466640 (.leaf 99768240) (.leaf 232792560))) (.node 432329040 (.node 359770320 (.leaf 340235280) (.leaf 387987600)) (.node 698377680 (.leaf 465585120) (.leaf 750109360))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1136575440 (.node 931170240 (.node 798145920 (.leaf 775975200) (.leaf 801841040)) (.node 949077360 (.leaf 944863920) (.leaf 1128148560))) (.node 1251260010 (.node 1222160940 (.leaf 1163962800) (.leaf 1248614640)) (.node 1319157840 (.leaf 1280359080) (.leaf 1417918320))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 764889840 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1668346680 (.node 1513151640 (.node 1474352880 (.leaf 1463267520) (.leaf 1496523600)) (.node 1587222000 (.leaf 1557919440) (.leaf 1629547920))) (.node 1836474640 (.node 1784742960 (.leaf 1736990640) (.leaf 1829084400)) (.node 2095133040 (.leaf 1862340480) (.leaf 2146864720))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2345832720 (.node 2198596400 (.node 2172730560 (.leaf 2161645200) (.leaf 2194901280)) (.node 2327925600 (.leaf 2228157360) (.leaf 2341619280))) (.node 2645370000 (.node 2589817230 (.leaf 2560718160) (.leaf 2618916300)) (.node 2677114440 (.leaf 2648015370) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2149907760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1430011440 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 3065102040 (.node 2922839920 (.node 2871108240 (.leaf 2860022880) (.leaf 2893278960)) (.node 2983977360 (.leaf 2954674800) (.leaf 3026303280))) (.node 3233230000 (.node 3181498320 (.leaf 3133746000) (.leaf 3225839760)) (.node 3543620080 (.leaf 3491888400) (.leaf 3546663120))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 3742588080 (.node 3624912720 (.node 3591656640 (.leaf 3569485920) (.leaf 3595351760)) (.node 3724680960 (.leaf 3647083440) (.leaf 3738374640))) (.node 4015671660 (.node 3957473520 (.leaf 3872821680) (.leaf 3986572590)) (.node 4073869800 (.leaf 4042125360) (.leaf 4211429040))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3558400560 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 4530501360 (.node 4351430160 (.node 4293729440 (.leaf 4290034320) (.leaf 4319595280)) (.node 4423058640 (.leaf 4380732720) (.leaf 4461857400))) (.node 4751706960 (.node 4622595120 (.leaf 4578253680) (.leaf 4629985360)) (.node 4943418480 (.leaf 4888643760) (.leaf 4955155920))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 5269577040 (.node 5021668080 (.node 4988412000 (.leaf 4966241280) (.leaf 4992107120)) (.node 5121436320 (.leaf 5043838800) (.leaf 5139343440))) (.node 5412427020 (.node 5354228880 (.leaf 5296030740) (.leaf 5383327950)) (.node 5470625160 (.leaf 5438880720) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 4960272240 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 4267863600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2814673680 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 5819814000 (.node 5690484800 (.node 5664618960 (.leaf 5608184400) (.leaf 5686789680)) (.node 5742216480 (.leaf 5716350640) (.leaf 5748185520))) (.node 6019350480 (.node 5936210280 (.leaf 5858612760) (.leaf 5975009040)) (.node 6148462320 (.leaf 6130204080) (.leaf 6246600360))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 6440594160 (.node 6362996640 (.node 6351911280 (.leaf 6340173840) (.leaf 6357027600)) (.node 6388862480 (.leaf 6385167360) (.leaf 6418423440))) (.node 6692786100 (.node 6536098800 (.leaf 6518191680) (.leaf 6666332400)) (.node 6780083310 (.leaf 6750984240) (.leaf 6809182380))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 6285399120 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 7116801120 (.node 7061374320 (.node 6983776800 (.leaf 6867380520) (.leaf 7004939760)) (.node 7087240160 (.leaf 7083545040) (.leaf 7113106000))) (.node 7255368120 (.node 7144940880 (.leaf 7138971840) (.leaf 7216569360)) (.node 7371764400 (.leaf 7353506160) (.leaf 7526959440))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 7815178800 (.node 7753782960 (.node 7682154480 (.leaf 7643355720) (.leaf 7748666640)) (.node 7781922720 (.leaf 7759752000) (.leaf 7785617840))) (.node 7932854160 (.node 7893784080 (.leaf 7837349520) (.leaf 7914947040)) (.node 8063087760 (.leaf 8031343320) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 7545217680 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 6835636080 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 16470073620 (.node 16373076720 (.node 8147739600 (.leaf 8118640530) (.leaf 16353677340)) (.node 16440974550 (.leaf 16411875480) (.leaf 16443619920))) (.node 16580003440 (.node 16555659120 (.leaf 16528271760) (.leaf 16564086000)) (.node 16743157200 (.leaf 16594783920) (.leaf 16747370640))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 17304246960 (.node 16942125200 (.node 16916259360 (.leaf 16890393520) (.leaf 16927344720)) (.node 17226649440 (.leaf 16993856880) (.leaf 17259905520))) (.node 17459442000 (.node 17351999280 (.leaf 17332464240) (.leaf 17420643240)) (.node 17592466320 (.leaf 17501767920) (.leaf 17614637040))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 16761064320 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 17808630840 (.node 17692234560 (.node 17666368720 (.leaf 17658978480) (.leaf 17671071600)) (.node 17760702960 (.leaf 17750432700) (.leaf 17769832080))) (.node 17952414480 (.node 17866828980 (.leaf 17837729910) (.leaf 17925027120)) (.node 17976758800 (.leaf 17960841360) (.leaf 17991539280))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 18623404800 (.node 18324100080 (.node 18287148880 (.leaf 18157819680) (.leaf 18313014720)) (.node 18390612240 (.leaf 18338880560) (.leaf 18569683440))) (.node 18748754640 (.node 18701002320 (.leaf 18656660880) (.leaf 18729219600)) (.node 18898523280 (.leaf 18856197360) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 18139912560 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 17625722400 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 8089541460 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 5587021440 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 19147188060 (.node 19055733840 (.node 19022477760 (.leaf 19011392400) (.leaf 19037258240)) (.node 19067826960 (.leaf 19063124080) (.leaf 19088989920))) (.node 19205386200 (.node 19166587440 (.leaf 19157458320) (.leaf 19176287130)) (.node 19263584340 (.leaf 19234485270) (.leaf 19321782480))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 19754111520 (.node 19554575040 (.node 19373514160 (.leaf 19357596720) (.leaf 19388294640)) (.node 19720855440 (.leaf 19709770080) (.leaf 19735635920))) (.node 20020160160 (.node 19956671280 (.leaf 19787367600) (.leaf 19966438800)) (.node 20125974960 (.leaf 20097757680) (.leaf 20145510000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 19349169840 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 20459879440 (.node 20408147760 (.node 20362502160 (.leaf 20295278640) (.leaf 20385977040)) (.node 20434013600 (.leaf 20419233120) (.leaf 20452489200))) (.node 20554213680 (.node 20485745280 (.leaf 20464582320) (.leaf 20543943420)) (.node 20573042490 (.leaf 20563342800) (.leaf 20602141560))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 21132391280 (.node 20873732880 (.node 20754352080 (.leaf 20718537840) (.leaf 20785050000)) (.node 21106525440 (.leaf 20990129160) (.leaf 21117610800))) (.node 21363194160 (.node 21184122960 (.leaf 21150866880) (.leaf 21353426640)) (.node 21494513040 (.leaf 21416915520) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 20660339700 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 20252952720 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 21849244560 (.node 21759257520 (.node 21649708080 (.leaf 21542265360) (.leaf 21692034000)) (.node 21815988480 (.leaf 21804903120) (.leaf 21830768960))) (.node 21950969040 (.node 21882500640 (.leaf 21856634800) (.leaf 21940698780)) (.node 21969797850 (.leaf 21960098160) (.leaf 21972036240))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 22514366160 (.node 22181805360 (.node 22115293200 (.leaf 22057095060) (.leaf 22151107440)) (.node 22386884520 (.leaf 22270488240) (.leaf 22503280800))) (.node 22750182000 (.node 22547622240 (.leaf 22529146640) (.leaf 22580878320)) (.node 22813670880 (.leaf 22759949520) (.leaf 22891268400))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 21998896920 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 23253390160 (.node 23088789360 (.node 22964301360 (.leaf 22919485680) (.leaf 23046463440)) (.node 23201658480 (.leaf 23156012880) (.leaf 23245999920))) (.node 23368791600 (.node 23337454140 (.leaf 23279256000) (.leaf 23366553210)) (.node 23512048560 (.leaf 23395652280) (.leaf 23547862800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 23944377600 (.node 23822438640 (.node 23667243600 (.leaf 23628444840) (.leaf 23783639880)) (.node 23911121520 (.leaf 23900036160) (.leaf 23925902000))) (.node 24156704880 (.node 23977633680 (.leaf 23951767840) (.leaf 24146937360)) (.node 24288023760 (.leaf 24210426240) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 23578560720 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 22913439120 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 21522730320 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 24650145520 (.node 24485544720 (.node 24361056720 (.leaf 24316241040) (.leaf 24443218800)) (.node 24598413840 (.leaf 24552768240) (.leaf 24642755280))) (.node 24763308570 (.node 24705110430 (.leaf 24676011360) (.leaf 24734209500)) (.node 24792407640 (.leaf 24765546960) (.leaf 24908803920))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 25341132960 (.node 25219194000 (.node 25063998960 (.leaf 24975316080) (.leaf 25180395240)) (.node 25307876880 (.leaf 25296791520) (.leaf 25322657360))) (.node 25553460240 (.node 25374389040 (.leaf 25348523200) (.leaf 25543692720)) (.node 25607181600 (.leaf 25566100560) (.leaf 25684779120))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 24944618160 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 26101865790 (.node 25995169200 (.node 25757812080 (.leaf 25712996400) (.leaf 25839974160)) (.node 26046900880 (.leaf 26039510640) (.leaf 26072766720))) (.node 26305559280 (.node 26162302320 (.leaf 26130964860) (.leaf 26189163000)) (.node 26460754320 (.leaf 26409022640) (.leaf 26577150600))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 26962855920 (.node 26745278560 (.node 26719412720 (.leaf 26704632240) (.leaf 26737888320)) (.node 26940448080 (.leaf 26771144400) (.leaf 26950215600))) (.node 27109751760 (.node 27081534480 (.leaf 27003936960) (.leaf 27103705200)) (.node 27236729520 (.leaf 27154567440) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 26615949360 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 25706949840 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 27527720220 (.node 27469522080 (.node 27436266000 (.leaf 27411323940) (.leaf 27443656240)) (.node 27498621150 (.leaf 27495387920) (.leaf 27502778160))) (.node 27805778000 (.node 27585918360 (.leaf 27559057680) (.leaf 27702314640)) (.node 27973905960 (.leaf 27857509680) (.leaf 27998596080))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 28361893560 (.node 28167899760 (.node 28116168080 (.leaf 28051503480) (.leaf 28134643680)) (.node 28346970960 (.leaf 28337203440) (.leaf 28359611280))) (.node 28506507120 (.node 28478289840 (.leaf 28400692320) (.leaf 28500460560)) (.node 28776741840 (.leaf 28633484880) (.leaf 28808079300))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 28012704720 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 28982673720 (.node 28895376510 (.node 28866277440 (.leaf 28840411600) (.leaf 28892143280)) (.node 28924475580 (.leaf 28899533520) (.leaf 28955813040))) (.node 29254265040 (.node 29202533360 (.leaf 29099070000) (.leaf 29232094320)) (.node 29395351440 (.leaf 29370661320) (.leaf 29409460080))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 30146636520 (.node 29758648920 (.node 29733958800 (.leaf 29719850160) (.leaf 29756366640)) (.node 29897215920 (.leaf 29875045200) (.leaf 30030240240))) (.node 30233933730 (.node 30204834660 (.leaf 30173497200) (.leaf 30229776720)) (.node 30263032800 (.leaf 30237166960) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 29564655120 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 28833021360 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 27391924560 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 24310194480 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 18989221680 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 19 3 10708457760) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (19 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 8147739600 =
      [0, 0, 465585120, 465585120, 2793510720, 2793510720, 13501968480, 13501968480, 14433138720, 14433138720, 22813670880, 22813670880, 25141596480, 25141596480, 25607181600, 30263032800, 30263032800, 35384469120, 35384469120, 41437075680, 41437075680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 19 3 8147739600 = 10708457760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 19 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 19 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 19 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 19 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 19 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 19 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 19 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 19 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 19 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 19 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 19 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 19 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 19 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 19 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 19 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 19 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 19 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 19 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 19 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 19 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 19 3 20 phases = true := by
  decide +kernel

theorem exactSample_19_3 :
    ramseyMaxGap ((19 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((10708457760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 19 3 (by decide) 10708457760 8147739600 phases ?_ phasesBound witnessGap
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
