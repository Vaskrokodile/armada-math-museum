import { useState } from "react";
import { motion } from "motion/react";
import { ArrowRight, Sparkle } from "@phosphor-icons/react";
import type { Exhibit } from "../types/exhibit";
import { MuseumCanvas } from "../three/MuseumCanvas";

interface HeroSectionProps {
  spotlightExhibits: Exhibit[];
  onExploreCollection: () => void;
  onFilterMerged: () => void;
  onOpenExhibit: (slug: string) => void;
}

export function HeroSection({
  spotlightExhibits,
  onExploreCollection,
  onFilterMerged,
  onOpenExhibit,
}: HeroSectionProps) {
  const [activeIdx, setActiveIdx] = useState(0);
  const current = spotlightExhibits[activeIdx] || spotlightExhibits[0];

  return (
    <section className="border-b border-white/8 bg-[#090B0F]">
      <div className="mx-auto grid max-w-[1400px] grid-cols-1 lg:grid-cols-12 gap-8 lg:gap-10 px-5 sm:px-8 pt-12 pb-12 lg:pt-16 lg:pb-16 min-h-[78dvh] items-center">
        <motion.div
          initial={{ opacity: 0, y: 12 }}
          animate={{ opacity: 1, y: 0 }}
          transition={{ duration: 0.45, ease: "easeOut" }}
          className="lg:col-span-5 flex flex-col items-start"
        >
          <span className="mb-5 font-mono text-[11px] uppercase tracking-[0.2em] text-[#60A5FA]">
            Armada Archive · 126 Lean 4 Proofs
          </span>

          <h1 className="text-4xl sm:text-5xl xl:text-[56px] font-semibold tracking-tighter leading-[1.05] text-[#F2F5FA]">
            The Mathematical Museum
          </h1>

          <p className="mt-5 max-w-[44ch] text-base text-[#9AA4B4] leading-relaxed">
            Every solved theorem, reduction, and counterexample formalized in Lean 4 with zero sorry axioms.
          </p>

          <div className="mt-8 flex flex-wrap items-center gap-3">
            <button
              type="button"
              onClick={onExploreCollection}
              className="inline-flex items-center gap-2 rounded-full bg-[#3B82F6] px-5 py-2.5 text-sm font-medium text-[#FFFFFF] hover:bg-[#2563EB] active:scale-[0.98] transition-all whitespace-nowrap"
            >
              <span>Explore Collection</span>
              <ArrowRight size={16} weight="bold" />
            </button>
            <button
              type="button"
              onClick={onFilterMerged}
              className="inline-flex items-center gap-2 rounded-full border border-white/15 bg-[#10141C] px-5 py-2.5 text-sm font-medium text-[#F2F5FA] hover:border-[#3B82F6]/60 active:scale-[0.98] transition-all whitespace-nowrap"
            >
              <span>Merged Exhibits</span>
            </button>
          </div>
        </motion.div>

        <div className="lg:col-span-7 flex flex-col gap-3">
          <div className="relative h-[360px] sm:h-[430px] lg:h-[470px] w-full">
            <MuseumCanvas exhibit={current} />
            <button
              type="button"
              onClick={() => onOpenExhibit(current.slug)}
              className="absolute top-4 left-4 inline-flex items-center gap-2 rounded-full border border-white/15 bg-[#10141C]/90 px-3.5 py-1.5 text-xs font-medium text-[#F2F5FA] backdrop-blur-sm hover:border-[#3B82F6]/70 transition-colors"
            >
              <Sparkle size={14} weight="bold" className="text-[#60A5FA]" />
              <span className="font-mono text-[#60A5FA]">{current.catalogNumber}</span>
              <span className="max-w-[200px] sm:max-w-[300px] truncate">{current.title}</span>
              <ArrowRight size={12} weight="bold" />
            </button>
          </div>

          <div className="flex flex-wrap items-center gap-2">
            {spotlightExhibits.map((ex, idx) => (
              <button
                key={ex.id}
                type="button"
                onClick={() => setActiveIdx(idx)}
                className={`rounded-full border px-3 py-1 text-xs font-medium transition-colors whitespace-nowrap ${
                  idx === activeIdx
                    ? "border-[#3B82F6] bg-[#3B82F6]/20 text-[#F2F5FA]"
                    : "border-white/10 bg-[#10141C] text-[#9AA4B4] hover:text-[#F2F5FA]"
                }`}
              >
                {ex.catalogNumber} · {ex.title.split("(")[0].trim().slice(0, 24)}
              </button>
            ))}
          </div>
        </div>
      </div>
    </section>
  );
}
