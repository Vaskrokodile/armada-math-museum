import { useMemo } from "react";
import katex from "katex";

interface DisplayEquationProps {
  latex: string;
  className?: string;
}

export function DisplayEquation({ latex, className = "" }: DisplayEquationProps) {
  const html = useMemo(() => {
    try {
      return katex.renderToString(latex, {
        displayMode: true,
        throwOnError: false,
        strict: false,
      });
    } catch {
      return katex.renderToString(String.raw`\text{Equation formatting unavailable}`, {
        displayMode: true,
        throwOnError: false,
      });
    }
  }, [latex]);

  return (
    <div
      className={`formal-plaque overflow-x-auto text-[15px] sm:text-[17px] text-[#111111] ${className}`}
      dangerouslySetInnerHTML={{ __html: html }}
    />
  );
}

interface MathProseProps {
  text: string;
  className?: string;
}

export function MathProse({ text, className = "" }: MathProseProps) {
  const parts = useMemo(() => {
    const tokens: Array<{ kind: "text" | "math" | "display" | "code"; value: string }> = [];
    const regex = /\$\$([^$]+)\$\$|\$([^$\n]+)\$|`([^`]+)`/g;
    let lastIndex = 0;
    let match: RegExpExecArray | null;
    while ((match = regex.exec(text)) !== null) {
      if (match.index > lastIndex) {
        tokens.push({ kind: "text", value: text.slice(lastIndex, match.index) });
      }
      if (match[1] !== undefined) {
        tokens.push({ kind: "display", value: match[1] });
      } else if (match[2] !== undefined) {
        tokens.push({ kind: "math", value: match[2] });
      } else if (match[3] !== undefined) {
        tokens.push({ kind: "code", value: match[3] });
      }
      lastIndex = regex.lastIndex;
    }
    if (lastIndex < text.length) {
      tokens.push({ kind: "text", value: text.slice(lastIndex) });
    }
    return tokens;
  }, [text]);

  return (
    <div className={`text-[15px] leading-relaxed text-[#404040] max-w-[62ch] space-y-2 ${className}`}>
      <p>
        {parts.map((tok, i) => {
          if (tok.kind === "text") {
            return <span key={i}>{tok.value}</span>;
          }
          if (tok.kind === "code") {
            return (
              <code
                key={i}
                className="border border-[#111111]/12 bg-[#F3F3F1] px-1.5 py-0.5 font-mono text-[12.5px] text-[#111111]"
              >
                {tok.value}
              </code>
            );
          }
          const rendered = katex.renderToString(tok.value, {
            displayMode: tok.kind === "display",
            throwOnError: false,
            strict: false,
          });
          if (tok.kind === "display") {
            return (
              <span
                key={i}
                className="block my-3 overflow-x-auto text-[#111111]"
                dangerouslySetInnerHTML={{ __html: rendered }}
              />
            );
          }
          return (
            <span
              key={i}
              className="mx-0.5 inline-block align-baseline text-[#111111]"
              dangerouslySetInnerHTML={{ __html: rendered }}
            />
          );
        })}
      </p>
    </div>
  );
}
